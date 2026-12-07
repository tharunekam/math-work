def source(m, prime):
    width = 48 if prime > 500 else 32
    intervals = [(lo, min(width, prime-lo)) for lo in range(0, prime, width)]
    text = "import InternalHitPages\nnamespace Erdos132.ExactInternalRows\nopen Erdos132.CircleSpokeTable\nset_option maxHeartbeats 0\nset_option maxRecDepth 500000\n"
    for lo, size in intervals:
        text += f"theorem page{m}_{lo} : page row{m} {lo} {size}=true := by decide +kernel\n"
    text += f"theorem checked{m} : certified row{m}=true := by\n  apply certify _ (by decide +kernel) (by decide +kernel)\n  intro d hd x hx\n  change x<{prime} at hx\n"
    for lo,size in intervals[:-1]:
        text += f"  by_cases h{lo} : x<{lo+size}\n  · exact from_page _ {lo} {size} page{m}_{lo} hd (by omega) (by omega)\n"
    lo, size = intervals[-1]
    text += f"  exact from_page _ {lo} {size} page{m}_{lo} hd (by omega) (by omega)\nend Erdos132.ExactInternalRows\n#print axioms Erdos132.ExactInternalRows.checked{m}\n"
    return text
