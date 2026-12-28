#!/bin/bash
# M(10) modulo 81 and 1814400. Run after build.sh and build128.sh, on 16 GB. The three programs run one at a time (up to 13 GB each).
mkdir -p .lake
t(){ s=$(date +%s); lake build "$@" > .lake/log.$1 2>&1; r=$?; echo "$1 exit $r $(( $(date +%s) - s ))s"; return $r; }
D=Dedekind.Data.M10mod81
t Dedekind.RotFinal && t ${D}Three && t ${D}Two && t ${D}One && t Dedekind.Main81 && t Dedekind.Main1814400 && t Neg81 && echo done
