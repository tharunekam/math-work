import Init

namespace SyntaxControl

set_option maxRecDepth 100000 in
/-- every odd prime factor of `p+1` (`p ∈ Q`) lies in `Q` -/
theorem demo0 : True := True.intro

set_option maxRecDepth 100000 in
/-- unique supply: an odd prime divides at most one `p+1` -/
theorem demo1 : True := True.intro

set_option maxRecDepth 100000 in
/-- L4: `x+1 = 2^b * ∏ (children of x)` -/
theorem demo2 : True := True.intro

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- The forced initial prime has 13 squared in its successor. -/
theorem demo3 : True := True.intro

end SyntaxControl
