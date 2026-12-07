from copy import deepcopy
from pathlib import Path
import json
from verify_one_active import replay

BASE=json.loads(Path(__file__).with_name('one-active-certificate.json').read_text())
def run():
    rejected={}
    def must_reject(name,substitute):
        case=deepcopy(BASE)
        substitute(case)
        try: replay(case)
        except (AssertionError,KeyError) as e:
            rejected[name]=type(e).__name__;return
        raise AssertionError('accepted corrupt fixture: '+name)
    def mixed(c):
        return next(pair for tree in c['roots'] for pair in tree['leaves'] if isinstance(pair[1],list))
    must_reject('alter_physical_domain',lambda c:c['inequalities'][5].__setitem__(0,-4))
    must_reject('double_root_and_omit_another',lambda c:c['roots'].__setitem__(1,deepcopy(c['roots'][0])))
    def break_facet(c):
        cycle=next(f for f in c['facets'] if len(f)>=4)
        cycle[0],cycle[1]=cycle[1],cycle[0]
    must_reject('crossed_boundary_facet',break_facet)
    must_reject('uncovered_subtree',lambda c:c['roots'][0]['leaves'].pop())
    must_reject('invalid_midpoint',lambda c:c['roots'][0]['splits'][0].__setitem__(1,c['roots'][0]['splits'][0][2]))
    must_reject('invalid_probability_sum',lambda c:mixed(c)[1][0].__setitem__(1,mixed(c)[1][0][1]+1))
    must_reject('invalid_pivot_index',lambda c:mixed(c)[1][0].__setitem__(0,9*512))
    # Select mask 111111111b apart from class 0; this valid policy floods both parities.
    must_reject('valid_but_expensive_policy',lambda c:mixed(c).__setitem__(1,[[9*510,100000000]]))
    def fake_guard(c):
        for tree in c['roots']:
            for row in tree['leaves']:
                if row[1]=='endpoint':
                    row[1]='chart'
                    return
    must_reject('unsupported_analytic_guard',fake_guard)
    return {'tamper_cases':len(rejected),'rejected':rejected}
if __name__=='__main__':print(json.dumps(run(),indent=2,sort_keys=True))

