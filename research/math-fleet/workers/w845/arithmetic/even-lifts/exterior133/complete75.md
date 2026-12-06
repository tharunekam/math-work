# Excluding degree 136 with the alternative odd inputs held through 75

The independent alternative degree-133 signing is Git blob 36b9e01971cb381dd466979d395b0cff8dc00809. If its five odd rows are held through weighted degree 75, all four even rows are free, and every later sign is free, there is no flat extension through degree 136.

Partition the cases by whether those five odd rows continue to agree through 79 and through 83. Agreement through 83 is the previous complete83.md result. If they agree through 79 but differ by 83, 1,989 raw prefixes comprise the three actual even outputs. If they agree through 75 but differ by 79, there are 624. In the corresponding first pass 199 and 244 cases reached the visit cap. The second pass left 22 and 70. The third pass exhausted all 92 with zero witnesses or caps. Counts and the explicit case IDs are recorded in earlier-odd-prefix-{first,second,third}.json.

The affine solver compares early and middle distances to seed135, and separately requires a change from the alternative witness by held+4. The first odd difference of the alternative witness from seed135 occurs by weighted degree 28, so the known early-change distance constraints apply to both populations. The full infinite question remains open.
