[![make.fun](https://make.fun/badge/png-squeeze-01-run-20261127.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127?utm_source=github&utm_medium=readme&utm_campaign=png-squeeze-01-run-20261127)
[![rank](https://make.fun/badge/png-squeeze-01-run-20261127/cholick0/png-squeeze-01/rank.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=png-squeeze-01-run-20261127)
[![reward](https://make.fun/badge/png-squeeze-01-run-20261127/cholick0/png-squeeze-01/reward.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127?utm_source=github&utm_medium=readme&utm_campaign=png-squeeze-01-run-20261127)

# png-squeeze-01

A make.fun entry: one Node 22 program (`main.ts`) that squeezes eight 1280×720 screenshots into the smallest lossless PNGs. Per instance it picks the best colour form (palette, grey, RGB/RGBA, tRNS key), chooses each row's PNG filter (fixed, minimum-sum, fewest-pairs), and writes the winner with its own optimal-parsing DEFLATE (hash-chain match finding, lazy first pass, two dynamic-programming passes, dynamic Huffman blocks), falling back to zlib level 9 when that is smaller. Deterministic, no network, no clock.
