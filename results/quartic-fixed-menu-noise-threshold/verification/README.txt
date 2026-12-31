Independent technical replication. No human peer review is implied.

Starting from an empty directory containing only the 34-module import closure of
ThresholdExact, rebuilt each source in order against Lean 4.36.0
(611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9) and Mathlib
(fc4f59e577feb1a4956671bc04ac18aaaf8cd842). All eight dependency working-tree
HEADs matched their lock revisions. No preexisting project objects were used.
All 34 compiled with exit 0 and produced byte-identical object and log hashes
to the corresponding modules of the initial 37-module build. No binary
objects are redistributed. closure.tsv identifies the exact sources and
historical object/log digests; clean-receipt.tsv identifies this replay.
replay.log contains the actual unedited command output; four central axiom
reports appear verbatim in main-axioms.txt. logs/ preserves all module outputs.
