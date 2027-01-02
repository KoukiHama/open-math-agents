#!/usr/bin/env bash
# A gap of 120 in .github/merger-push-gap (tools/merger_spacing.sh gap_held): 120 s between two landings while GitHub takes
# them, 180 for an hour after a push that failed or a read that it refused, and never under 91. At 180 nothing changes.
# No network. Run: bash tests/test_merger_gap_held.sh
set -uo pipefail
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
source "$(dirname "$0")/../tools/merger_spacing.sh"
export GITHUB_WORKSPACE=$T OMA_WRITER_SPACING=1 OMA_WRITER_CLOCK=$T/clock MERGER_PUSH_KILL=60; mkdir -p "$T/base/.github"
FAILS=0; fail() { echo "FAIL: $*" >&2; FAILS=$((FAILS + 1)); }
now=$(date +%s)
gap() { echo "$1" > "$T/base/.github/merger-push-gap"; }
left() { local l; echo "$now" > "$T/clock"; rm -f "$T/clock.ordinary"; l=$(writer_gap_remaining "$now"); [[ $l == "$1" ]] || fail "$2: $l s, want $1"; }
clean() { rm -f "$T"/gap-* "$T/gh-failfast.tsv" "$T/rest-wait"; }
send() { echo $(( now - 1000 )) > "$T/clock"; rm -f "$T/clock.ordinary"; writer_transport "$@"; }   # (its turn has come)

gap 120; left 120 "no refusal"
send true || fail "a good push"; left 120 "after a good push"; [[ ! -e $T/gap-push-open ]] || fail "the push is over"
# any push that fails, and for an hour
for what in "exit 1" "exit 128" "exec sleep 9"; do
  clean; if MERGER_PUSH_KILL=60 send bash -c "$what" > /dev/null 2>&1; then [[ $what == *sleep* ]] || fail "[$what] passed"; fi
  [[ $what == *sleep* ]] && left 120 "a slow push that lands" || left 180 "after [$what]"
done
clean; timeout() { return 124; }; ! send true || fail "a push cut by its limit"; unset -f timeout; left 180 "a push cut by its limit"
send true; left 180 "a good push after it: the hour goes on"
touch -d '59 minutes ago' "$T/gap-refused-at"; left 180 "59 minutes later"
touch -d '61 minutes ago' "$T/gap-refused-at"; left 120 "61 minutes later"
# a worker stopped in its push
clean; ( send bash -c 'kill -9 $PPID; sleep 1' ) 2> /dev/null; : > "$T/gap-push-open"; left 180 "stopped in its push"
send true; left 180 "stopped in its push, then a good one"
# not its turn: nothing was sent, nothing is noted
clean; echo "$now" > "$T/clock"; writer_transport true; [[ $? == 75 && ! -e $T/gap-refused-at && ! -e $T/gap-push-open ]] || fail "not its turn"
# a Git read that GitHub refused
clean; echo $(( now - 3000 )) > "$T/gh-failfast.tsv"; left 180 "a refused read 50 minutes ago"
echo $(( now - 3700 )) > "$T/gh-failfast.tsv"; left 120 "a refused read over an hour ago"
echo junk > "$T/gh-failfast.tsv"; left 120 "a broken line"
# an answer of GitHub's API that said to wait
clean; : > "$T/rest-wait"; left 180 "the API said to wait"; touch -d '61 minutes ago' "$T/rest-wait"; left 120 "it said so an hour ago"
# the floor, and every other value as before, refused or not
for held in 0 1; do
  clean; (( ! held )) || : > "$T/gap-refused-at"
  gap 180; left 180 "180, $held"; gap 300; left 300 "300, $held"; gap 0; left 91 "0, $held"; gap 60; left 91 "60, $held"; gap 91; left 91 "91, $held"
  gap 100; left 100 "100, $held"; gap 120; left $(( held ? 180 : 120 )) "120, $held"; gap 150; left $(( held ? 180 : 150 )) "150, $held"
done
# the file missing, unreadable (here a directory) or not one number: 180, never 91 by mistake
clean; f=$T/base/.github/merger-push-gap
for odd in '' ' ' '\n' 'junk\n' '12O\n' '1 20\n' ' 120\n' 'x-120\n' '120 # since noon\n' '120\n150\n' '1200000\n'; do printf "$odd" > "$f"; left 180 "[$odd]"; done
rm "$f"; left 180 "no file"; mkdir "$f"; left 180 "not a file"; rmdir "$f"
for same in '120' '120\r\n'; do printf "$same" > "$f"; left 120 "[$same]"; done
# the early turn (from the start of a whole group's push): never under 91 s after its end
clean; gap 120
for took in 10 29 50; do
  echo "$now" > "$T/clock"; echo "$(( now - took )) $now" > "$T/clock.ordinary"; l=$(OMA_ORDINARY_GROUP_TURN=1 writer_gap_remaining "$now")
  want=$(( 120 - took > 91 ? 120 - took : 91 )); [[ $l == "$want" ]] || fail "a push of $took s: $l s, want $want"
done
(( FAILS == 0 )) || { echo "$FAILS failures" >&2; exit 1; }
echo "merger gap: all checks passed"
