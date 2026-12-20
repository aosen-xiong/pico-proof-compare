# Measurement protocol

Record the Git commit, system version, solver and options, hardware, theorem ID, assumptions, elapsed time, peak memory, and verification result. Record cold and warm runs separately. Exclude toolchain installation and vendored library source from proof size. For evolution experiments, keep the initial failing revision and measure edits needed to regain verification. Treat unverified files as missing results.
