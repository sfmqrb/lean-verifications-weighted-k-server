#!/bin/sh
# Run as "sh review/Check.sh" from the root of the extracted project.
set -eu
test -f Verify.lean
if command -v sha256sum >/dev/null 2>&1
then
  sha256sum -c SHA256SUMS
fi
lean --version
lake --version
lake exe cache get $(cat review/MathlibImports.txt)
lake build
lake env lean -DwarningAsError=true Verify.lean
lake env lean -DwarningAsError=true review/Statements.lean
lake env lean -DwarningAsError=true review/Alignment.lean
lake env lean -DwarningAsError=true review/Independence.lean
lake env lean --run review/Replay.lean
