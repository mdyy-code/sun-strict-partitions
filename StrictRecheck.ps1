# Requires PowerShell 7 with Add-Type.
$ErrorActionPreference = 'Stop'
Add-Type -Path (Join-Path $PSScriptRoot 'StrictRecheck.cs') -CompilerOptions '/optimize+', '/checked+'
$rows = Get-Content -LiteralPath (Join-Path $PSScriptRoot 'Exceptions.txt')
[StrictRecheck]::Run($rows)
