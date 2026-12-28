#!/bin/bash
# M(10) modulo 128 and 604800. Run after build.sh, on 16 GB. The count files run one at a time, because of their memory; this takes more than a day.
# Finished files are kept, so the script can be stopped and started again. The logs go to .lake/log.*
mkdir -p .lake
t(){ s=$(date +%s); lake build "$@" > .lake/log.$1 2>&1; r=$?; echo "$1 exit $r $(( $(date +%s) - s ))s"; return $r; }
for f in Dedekind/Data/M10mod128Count*.lean; do t Dedekind.Data.$(basename $f .lean) || exit 1; done
t Dedekind.Main128 && t Neg128 && echo done
