# PICO in Rattle AnTT

This checkpoint includes the static typing lemmas, runtime semantics, dynamic dispatch and direct field-write safety. See NEXT-STAGE.md for proof coverage. The full PICO port is unfinished.

- Rocq source https://github.com/aosen-xiong/pico-rocq at 5a085ce10194284053ba4051672b9d0f9117600d
- AnTT https://github.com/anthropics/rattle at 3237c1496bb7566637d2bacf51c67d8c984d4e56
- Bundled std and native source trees in vendor/antt/lib come from the pinned checkout. Symlinks were resolved for portability. Their license and notices are under vendor/antt.

## Run

On Linux x86-64 extract the previously saved antt-checker-linux-x86_64-3237c14.zip beside pico-antt. The two directories should be siblings. No Git checkout or Rust compilation is needed with these binaries.

```sh
(cd antt-checker-linux-x86_64 && sha256sum -c SHA256SUMS)
chmod +x antt-checker-linux-x86_64/antt antt-checker-linux-x86_64/antt-core
cd pico-antt
bash check.sh
bash check.sh --quick src/Bigstep.antt
```

The default command uses a fresh cache and audits with both kernels. Quick mode trusts local cache entries and is for editing only. On the Linux workspace, a warm check of the unchanged Bigstep module took 0.23 s. Fresh elaboration took 3.77 s before the separate kernel audit. See dispatch-check.log.

For other environments, use compatible local AnTT binaries by setting ANTT_BIN and ANTT_CORE to absolute executable paths. A source build on supported platforms can use the following from the pinned Rattle checkout. This checkpoint was tested on Linux x86-64 only. Native macOS compatibility has not been tested.

```sh
cd antt
CARGO_PROFILE_DEV_OVERFLOW_CHECKS=true CARGO_PROFILE_DEV_LTO=off cargo +stable build -p antt -p antt-core --locked -j 2
```

Set ANTT_ROOT to that antt directory or place the checkout beside pico-antt. To repeat the optional comparison of all 212 finite adaptation equations, run python3 compare-vpa.py ../pico-rocq/ViewpointAdaptation.v from pico-antt with the Rocq checkout alongside.

## Representation

Native naturals model indices. Indexed type-valued derivations encode Rocq propositions. Cubical paths model equality. Products and dependent pairs represent conjunctions and existentials. This preserves computational evidence and does not establish proof irrelevance or formal equivalence with Rocq. The native nat extension is enabled. The kernel audit covers AnTT terms only.

The evaluation rules inline intermediate equalities for frame, body, updated heap and environment. SCall x m y args follows Typing.v and Bigstep.v. Exceptional method bodies return the callee environment as in the source. The runtime-type preservation lemma covers all result tags. The finite read laws are discharged by exhaustive pattern matching. No proof holes or additional axioms are used.
