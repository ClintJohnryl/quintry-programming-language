@echo off
rem Builds quintry.exe and packs a downloadable zip.
rem Run from cmd or PowerShell in a checkout of this repository.
rem Requires the Rust MSVC toolchain and Visual Studio Build Tools (C++).
setlocal
cd /d "%~dp0.."

set "VSWHERE=%ProgramFiles(x86)%\Microsoft Visual Studio\Installer\vswhere.exe"
if not exist "%VSWHERE%" (
    echo error: vswhere not found - install Visual Studio Build Tools with the C++ workload
    exit /b 1
)
for /f "usebackq tokens=*" %%i in (`"%VSWHERE%" -latest -products * -requires Microsoft.VisualStudio.Component.VC.Tools.x86.x64 -property installationPath`) do set "VSPATH=%%i"
if not defined VSPATH (
    echo error: no Visual Studio C++ toolchain found
    exit /b 1
)
call "%VSPATH%\VC\Auxiliary\Build\vcvars64.bat" >nul
if errorlevel 1 exit /b 1

rem Static CRT: the .exe runs without the Visual C++ redistributable.
set RUSTFLAGS=-C target-feature=+crt-static
cargo build --release -p qsc
if errorlevel 1 exit /b 1
cargo build --release -p quintry-rt
if errorlevel 1 exit /b 1

rem Respect an explicit target (CI sets the MSVC triple); otherwise use the
rem native output directory.
set "BIN=target\release\quintry.exe"
if defined CARGO_BUILD_TARGET set "BIN=target\%CARGO_BUILD_TARGET%\release\quintry.exe"

set "OUT=dist\quintry-windows-x86_64"
if exist "%OUT%" rmdir /s /q "%OUT%"
mkdir "%OUT%"
copy /y "%BIN%" "%OUT%\" >nul
copy /y target\release\quintry_rt.lib "%OUT%\" >nul
copy /y README.md "%OUT%\" >nul
copy /y CHANGELOG.md "%OUT%\" >nul
if exist dist\THIRD_PARTY_LICENSES.txt copy /y dist\THIRD_PARTY_LICENSES.txt "%OUT%\" >nul
mkdir "%OUT%\docs" "%OUT%\examples" 2>nul
copy /y docs\GETTING_STARTED.md "%OUT%\docs\" >nul
copy /y docs\GRAMMAR.md "%OUT%\docs\" >nul
copy /y examples\*.q "%OUT%\examples\" >nul
if exist LICENSE copy /y LICENSE "%OUT%\" >nul
if exist assets\logo.png copy /y assets\logo.png "%OUT%\" >nul
copy /y assets\quintry.ico "%OUT%\" >nul
xcopy /e /i /y assets\icons "%OUT%\icons" >nul
if exist dist\SHA256SUMS.txt del dist\SHA256SUMS.txt
if exist "%OUT%.zip" del "%OUT%.zip"
powershell -NoProfile -Command "Compress-Archive -Path '%OUT%\*' -DestinationPath '%OUT%.zip'"
if errorlevel 1 exit /b 1

powershell -NoProfile -Command "Get-ChildItem dist\*.zip,dist\*.tar.gz -ErrorAction SilentlyContinue | ForEach-Object { $h = (Get-FileHash $_.FullName -Algorithm SHA256).Hash.ToLower(); $line = '{0}  {1}' -f $h, $_.Name; Add-Content -Path dist\SHA256SUMS.txt -Value $line }"

echo packaged:
dir /b dist
