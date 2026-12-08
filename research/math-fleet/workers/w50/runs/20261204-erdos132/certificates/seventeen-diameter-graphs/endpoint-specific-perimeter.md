# Endpoint-specific positive rank charts at order seventeen

For m diameter endpoints, their strictly convex polygon has perimeter at least mL₁ and at most πD. Hence m²·49>(C+1)·484 implies (C+1)L₁²<D². With A=L₁², B=D²−L₇² and H=L₇²−L₁² this is CA<H+B, whereas the independently established gap bound D²<2L₇² gives B<A+H. As in thirteen-rank-gap-chart.md, take a=CA, b=H+B−CA, c=B and d=A+H−B. Then Z=(C−1)ac+Cad+Cbc+Cbd satisfies ZA=H(2ac+ad) and ZB=H((C+1)ac+Cbc). All substituted quantities have positive parameters, so a homogeneous nonzero row with one weak sign excludes a diagram.

| Endpoints | C | Permitted cyclic quartet rank words | Eligible diameter orbits |
|---:|---:|---:|---:|
|7|3|107533|1|
|8|5|106073|10|
|9|7|105117|36|
|10|9|104557|115|
|11|11|104277|259|
|12|13|104057|462|
|13|16|104057|522|

The implementation rebuilds the diagonal-order, oriented-area and Gram filters from scratch, first recovering the 108388 quartet words before the end-gap chart. At orders twelve and thirteen it reproduces the same absolute rank mask, despite their distinct perimeter constants. For smaller endpoint orders the appropriate weaker mask is required. Node verify_lower_endpoints.js 11 65, for example, uses eleven endpoints and at most 65 internal branching nodes per graph, retaining a nonzero frontier as open. Initial rank conditions are reconstructed from the diameter edges alone.
