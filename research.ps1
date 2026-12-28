# Run from any directory. Pass absolute paths for files outside the checkout.
$ErrorActionPreference = 'Stop'
$python = $env:LEAN_RESEARCH_PYTHON
if (-not $python) {
    foreach ($name in 'python', 'python3') {
        $candidate = Get-Command $name -CommandType Application -ErrorAction SilentlyContinue
        if ($candidate) {
            $python = $candidate.Source
            break
        }
    }
}
if (-not $python) { throw 'Set LEAN_RESEARCH_PYTHON to the Python 3.11+ executable.' }
Push-Location -LiteralPath $PSScriptRoot
try {
    & $python -B -X utf8 -m engine @args
    if ($LASTEXITCODE -ne 0) { throw "Research engine exited with $LASTEXITCODE" }
} finally { Pop-Location }
