"""Check the four-selector bound and the resulting L1 radius after mass transport."""
from fractions import Fraction
import json
from three_policy_ball import FULL_AND_PIVOT, certify


if __name__ == '__main__':
    rows = (*FULL_AND_PIVOT, ((1,2,6,8,10,11),3))
    result = certify(rows)
    assert result['sum_mixed_max'] == 104
    energy = Fraction(result['unordered_energy_bound'])
    assert energy == Fraction(1,52)
    radius = Fraction(1,13) + 4*(Fraction(1,50)-energy)
    assert radius == Fraction(2,25)
    result['outer_transport_radius_l1'] = str(radius)
    result['transported_unordered_bound'] = '1/50'
    print(json.dumps(result,indent=2))
