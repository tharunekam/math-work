# Only count-transport rewrites remained

The 99-declaration attempt exited 1 after35.51seconds. Its only errors were in counts_transpose and counts_reflectRow, where unfolding the map before applying filtered_holes_card prevented the specialized rewrite. The retry separates those simplifier phases. The other repaired modules produced no errors; a full clean compile and axiom audit is still required.
