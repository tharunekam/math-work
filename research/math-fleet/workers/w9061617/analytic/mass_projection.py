"""Extract the positive Chebyshev mass endpoint in the verified W843 proof.

The direct mass target ends after the explicit formula comparison. The later
prime-extraction argument is still used by the separate gap target.
"""
import hashlib

DENSITY_SHA = "d92e00c4eecd6f1b981525db1b72a70c48cda8d664f78fb43aff59578b36aeb0"
SIGNED_SHA = "526e38a3266fa5253bfdbc117401cb16ec8ae1d547143d37415ee58dd6722681"
MASS_TYPE = "OMA.R_Erdos687_erdos_687_parts_iii_R3_H1_R1_H1_R1.H1"
DIRECT_ROOT = f"""theorem registered_mass : {MASS_TYPE} :=
  registered_mass_of_real_window (È.w843_mass_window (θ := 5/8)
    (by norm_num) (by norm_num) Ì.ao5 ⟨133/50, by norm_num, É.w843_density_exact⟩ Â.ar6)
"""

def checked(data, sha):
    if hashlib.sha256(data).hexdigest() != sha:
        raise ValueError("Unexpected input to the mass projection")
    return data.decode("utf-8")


def mass_projection(density):
    original = checked(density, DENSITY_SHA)
    head = original.index("lemma w843_window ")
    end = original.index("\nend È", head)
    theorem = original[head:end]
    result = theorem[:theorem.index(" have wu:Ö (k+h)-𝔳 (k+h)")] + " exact bdy"
    changes = [
        ("lemma w843_window ", "lemma w843_mass_window "),
        (" - Ö n ∧\n      ∃ p : ℕ, p.Prime ∧ n < p ∧ ((p-n : ℕ) : ℝ) ≤ (n : ℝ)^θ := by",
         " - Ö n := by"),
        ("((𝔞 hθ₁.2 (64*V)).and (𝔞 half 48)))", "(𝔞 hθ₁.2 (64*V)))"),
        ("obtain ⟨⟨hxe,anx⟩,hE3,hE4⟩", "obtain ⟨⟨hxe,anx⟩,hE3⟩"),
    ]
    for previous, replacement in changes:
        if result.count(previous) != 1:
            raise ValueError("Expected exactly one endpoint match: " + previous)
        result = result.replace(previous, replacement)
    return theorem, result


def signed_replay(density, signed):
    original = checked(density, DENSITY_SHA)
    base = checked(signed, SIGNED_SHA)
    anchor = "\nend È\nend\nsection\nnamespace É"
    # All local aliases and preliminary declarations needed for the endpoint
    # are in this prefix of the signed source, including the old 2/3 result.
    point = base.index(anchor, base.index(" have bdy:h/2 ≤ Ö (k+h)-Ö k"))
    start = original.index("def W843Density ")
    end = original.index("lemma w843_window ", start)
    prefix = base[:point]
    return (prefix + "\n\n" + original[start:end] + mass_projection(density)[1]
            + "\n#print axioms w843_mass_window\nend È\nend\nend Fleet687.ZeroFreeRegion\n").encode()
