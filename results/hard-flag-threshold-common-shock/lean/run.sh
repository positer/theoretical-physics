#!/bin/bash
set -eu
cd "$(dirname "$0")"; . ./env
for i in "$@"; do
 echo "compiling $i"
 if lean -o "$i.olean" "$i.lean" >"$i.log" 2>&1; then c=0; else c=$?; fi
 cat "$i.log"; echo "$i EXIT $c"; ((c==0)) || exit "$c"
done
