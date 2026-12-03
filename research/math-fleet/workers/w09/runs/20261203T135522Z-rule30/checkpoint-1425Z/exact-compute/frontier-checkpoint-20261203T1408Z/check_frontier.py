"""Compare x(2^k+r,-2^k) with c(r) using the autonomous west strip."""

import json


def strip_orbit(width):
    """Return every distinct prefix state, followed by its eventual cycle indices."""
    mask = (1 << width) - 1
    state = 1
    first = {}
    states = []
    while state not in first:
        first[state] = len(states)
        states.append(state)
        state = ((state << 2) ^ ((state << 1) | state)) & mask
    onset = first[state]
    return states, onset, len(states) - onset


def analyze(width):
    states, onset, period = strip_orbit(width)
    assert period & (period - 1) == 0

    def state_at(t):
        if t < onset:
            return states[t]
        return states[onset + (t - onset) % period]

    def mismatch_offsets(h):
        return [
            r for r in range(width)
            if ((state_at(h + r) ^ state_at(r)) >> r) & 1
        ]

    # Every larger power of two has the same phase and is already in the cycle.
    stable_k = (max(onset, period) - 1).bit_length()
    mismatches = mismatch_offsets(1 << stable_k)
    earlier = {k: mismatch_offsets(1 << k) for k in range(stable_k)}
    first_agreeing_k = 1 + max((k for k, d in earlier.items() if d != mismatches), default=-1)
    return {
        "width": width, "onset": onset, "period": period,
        "cycle_hex": [hex(u) for u in states[onset:]],
        "repeated_state_hex": hex(state_at(onset + period)),
        "raw_18th_state_hex": hex(state_at(18)),
        "dyadic_cycle_argument_valid_from_k": stable_k,
        "established_stable_mismatch_offsets_from_k": first_agreeing_k,
        "stable_mismatch_offsets": mismatches,
        "earlier_dyadic_mismatch_offsets": earlier,
    }


if __name__ == "__main__":
    result = [analyze(19), analyze(101)]
    assert result[0]["onset"] == 20 and result[0]["period"] == 4
    assert result[0]["stable_mismatch_offsets"] == [18]
    assert result[0]["established_stable_mismatch_offsets_from_k"] == 2
    assert result[1]["onset"] == 134 and result[1]["period"] == 8
    print(json.dumps(result, indent=2))
