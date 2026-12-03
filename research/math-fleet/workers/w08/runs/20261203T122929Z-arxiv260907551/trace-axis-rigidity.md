# Trace-axis family: an all-dimensional research lemma

This is an informal mathematical result for a strict subclass of arXiv 2609.07551, Conjecture 9.1. It is not a proof of the registered arbitrary-cubic target, and has not been Lean checked. The published fourth-order obstruction is taken from Nielsen–Okamura, arXiv:2609.07551v2, equation (9.2). The calculation and compatibility argument below are our research.

Let V be a finite-dimensional real Euclidean space and let a:Ω→V be smooth on a connected open domain. Put

K_x(u,v)=⟨a(x),u⟩v+⟨a(x),v⟩u+⟨u,v⟩a(x).

If the published obstruction E_K(x;h) vanishes for every x and h, then a, and hence K, is constant. In particular local midpoint invariance implies constancy for this family, in every dimension. The dependence of a on x is unrestricted at the outset.

## Algebraic calculation

At a fixed point write A=Da, H=⟨h,h⟩, t=⟨a,h⟩, α=⟨h,Ah⟩, β=⟨a,Ah⟩, and c=Aa. Direct expansion gives

E_K(h)=(12tα−2Hβ+10H⟨c,h⟩)h+2Hα a+5H²c.

Indeed q=K(h,h)=2th+Ha and B_h(h,h)=2αh+HAh. The three terms 2K(h,B_h(h,h)), 5B_q(h,h), −4B_h(h,q) respectively contribute

- (8tα+2Hβ)h+6Hαa+2HtAh;
- (20tα+10H⟨c,h⟩)h+10HtAh+5H²c;
- (−16tα−4Hβ)h−4Hαa−12HtAh.

Suppose a≠0, set e=a/‖a‖ and evaluate at h=e. If α=⟨e,Ae⟩, the equation becomes ‖a‖(22αe+5Ae)=0. Pairing with e gives 27α=0, and then Ae=0. Thus Aa=0.

For every nonzero h orthogonal to a, the same formula reduces to −2Hβ h+2Hα a=0. Orthogonality implies β=α=0. Therefore A maps a⊥ to itself and has zero quadratic form there. Polarization shows that its restriction to a⊥ is skew-adjoint. Together with Aa=0, this makes A skew-adjoint on all of V. The argument includes dimension one, where Aa=0 already forces A=0; dimension zero is immediate.

## Differential compatibility

On the open set a≠0, the equation ∂_i a_j=−∂_j a_i is the Euclidean Killing equation. Commuting mixed derivatives and cycling i,j,k gives ∂_i∂_j a_k=−∂_i∂_j a_k, hence every second derivative vanishes. Thus DA=0 on this open set.

Differentiate Aa=0 in direction v. Since DA=0, this yields A²v=0. Skew-adjointness then gives ‖Av‖²=−⟨v,A²v⟩=0, so Da=0 wherever a≠0.

Every nonzero level set of a is relatively open, by local constancy, and relatively closed, by continuity. Connectedness of Ω implies that any such nonempty level set equals Ω. If there is no nonzero level set, a is identically zero. This proves the subclass assertion.

## Remaining gap

A general totally symmetric cubic field need not have this trace-axis form. Neither this lemma nor finite-dimensional pointwise nullspace experiments establish that form or force all derivatives of a general field to vanish. A full solution must address arbitrary cubic tensors and justify the passage from local midpoint invariance to its differential consequences in the exact Lean statement.
