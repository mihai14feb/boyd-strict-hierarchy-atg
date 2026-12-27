#!/bin/bash
# Replay every declaration of each Boyd module through the kernel (leanchecker).
cd "$(dirname "$0")/../lean"
out=../verif/leanchecker.txt; : > $out
for f in $(ls Boyd/*.lean | sed 's#/#.#; s#\.lean$##'); do
  s=$(date +%s)
  r=$(lake env leanchecker "$f" 2>&1); st=$?
  e=$(date +%s)
  if [ $st -eq 0 ]; then res=ok; else res="FAILED ($st): $(echo "$r" | tail -2 | tr '\n' ' ')"; fi
  echo "$f | $res | $((e-s)) s" | tee -a $out
done
