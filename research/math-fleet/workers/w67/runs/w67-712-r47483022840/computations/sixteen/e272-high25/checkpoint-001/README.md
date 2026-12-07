# E272 high-parent H25 search checkpoint

This is a partial checkpoint of the exhaustive H25 search from the complete 32,684-type E219 parent filter. The completed batch indices and native counts are recorded in checkpoint.json. Every completed batch returned zero children. The remaining parent batches are in progress.

The source extends the verified H24 restorer to a budget of four new holes. It also applies the complete E218/H17 cut at the inherited thirty-blank bound. Ordinary saturation follows from the earlier H26 repair packet. Each batch streams every orientation directly into the native restorer and records a full row-stream digest and per-type counts.

Compile enumerate.cpp and restore.cpp with a C++20 compiler, optimization and popcount support, naming the binaries enumerate and restore in this directory. Run python3 run.py with lane and lane-count arguments, using lanes 0 through 3 and lane-count 4. The script generates fresh journals and can resume completed journals with matching source hashes. Input words, completed native receipts and the exact sources are included.
