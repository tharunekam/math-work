module
prelude
public import Init

@[expose] public section
namespace Erdos41.TripleDensityTransport

/-- For t³=19/20, t²>966/1000. Add 128 downward-rounded millionths
of 3t²(t³)^j/(3j+2) in the exact positive series. -/
def term (j : Nat) : Nat :=
  1000000*3*966*19^j/(1000*20^j*(3*j+2))

theorem tent_integral :
    966^3*20^2<1000^3*19^2 ∧ ((List.range 128).map term).sum=3718080 ∧
    743*1000000<200*3718080 := by decide +kernel

/-- K=2 cubert(22) + sqrt(88/7) + sqrt(44/21) < 10.61. -/
theorem replacement_cost :
    8*22*1000^3<5605^3 ∧ 88*1000^2<7*3546^2 ∧
    44*1000^2<21*1448^2 ∧ 5605+3546+1448<10610 := by decide +kernel

/-- A≥103/100 and B≤34 for the truncated convolution at tau=1/16. -/
theorem rounded_coefficients :
    16*300^3≤27*15^2*43^3 ∧ 16^5≤102^3 ∧
    18*880*25<7*22*2620 := by decide +kernel

/-- The concave function (103/100)t−(34/880)t^5 is above 99/100
at both ends of [1,17/10]. The one-term bound suffices to its right. -/
theorem endpoints :
    99*880+34*100≤103*880 ∧
    99*880*10^5+34*100*17^5≤103*17*880*10^4 ∧
    99*75*10≤44*17*100 := by decide +kernel

/-- (7/12)(99/100)[(2/9)(22/25)(743/200)−4/7]/[22(1061/100)] > 1/2620. -/
theorem margin :
    2620*7*99*(2*22*743*7-4*9*25*200) >
      12*(9*25*200*7)*22*1061 := by decide +kernel

/-- G(4/3)=∫₀∞ exp(−u³)du. The even Taylor polynomial through 120
on [0,3] integrates to an upper bound using these trillionth roundings. -/
def factorial : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*factorial n

def taylorTerm (j : Nat) : Nat :=
  let d := (3*j+1)*factorial j
  let n := 3^(3*j+1)*10^12
  if j%2=0 then (n+d-1)/d else n/d

theorem gamma_upper :
    ((List.range 121).filter (fun j => j%2==0) |>.map taylorTerm |>.sum) =
    ((List.range 121).filter (fun j => j%2==1) |>.map taylorTerm |>.sum) + 892979511629 ∧
    892979511629*(27*2^27)*10^7 + 10^12*10^7 < 8929796*10^12*(27*2^27) ∧
    7*8929796^3*2620*10^6 < (414995*2620+10^6)*12*(10^7)^3 := by decide +kernel

end Erdos41.TripleDensityTransport
#print axioms Erdos41.TripleDensityTransport.tent_integral
#print axioms Erdos41.TripleDensityTransport.replacement_cost
#print axioms Erdos41.TripleDensityTransport.rounded_coefficients
#print axioms Erdos41.TripleDensityTransport.endpoints
#print axioms Erdos41.TripleDensityTransport.margin
#print axioms Erdos41.TripleDensityTransport.gamma_upper
