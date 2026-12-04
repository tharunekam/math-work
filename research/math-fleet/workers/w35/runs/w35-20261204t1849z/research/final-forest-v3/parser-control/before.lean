import Init

namespace SyntaxControl

/-- every odd prime factor of `p+1` (`p ∈ Q`) lies in `Q` -/
set_option maxRecDepth 100000 in
theorem demo0 : True := True.intro

/-- unique supply: an odd prime divides at most one `p+1` -/
set_option maxRecDepth 100000 in
theorem demo1 : True := True.intro

/-- L4: `x+1 = 2^b * ∏ (children of x)` -/
set_option maxRecDepth 100000 in
theorem demo2 : True := True.intro

/-- The forced initial prime has 13 squared in its successor. -/
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem demo3 : True := True.intro

end SyntaxControl
