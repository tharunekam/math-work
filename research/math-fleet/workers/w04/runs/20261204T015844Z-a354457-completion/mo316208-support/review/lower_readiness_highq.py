"""Extend the pinned w09 lower-slot calculation to the entire C181 radius menu."""

import ast
import hashlib
import json
import re
from pathlib import Path

from paired_audit import context, eligible


HERE = Path(__file__).resolve().parent


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def main():
    saved = (HERE/'lower-readiness.json').read_bytes()
    previous = json.loads(saved)
    assert digest(saved) == '3a27280faa312c3ba4200a2fe5a75c7eb9acedbb6c553454ba1bed12d566e519'
    sources = json.loads((HERE/'lower-inputs.json').read_text())
    for name, row in sources.items():
        raw = row['content'].encode()
        assert digest(raw) == previous['sources'][name]['sha256']
        assert hashlib.sha1(f'blob {len(raw)}\0'.encode()+raw).hexdigest() == row['git_blob']
    source = sources['search.cpp']['content']
    assert 'out.size()>=64' in source and 'cap=t+15;' in source
    schedules = {}
    for side in ('tail', 'head'):
        schedules[side] = tuple(map(int, re.search(r' '+side+r' = \{([^}]+)\}', source)[1].split(',')))
    seams = next(node.value for node in ast.parse(sources['lift48.py']['content']).body
                 if isinstance(node,ast.Assign) and node.targets[0].id == 'SEAMS')
    first = {x%48:x for _,_,_,word in ast.literal_eval(seams) for x in word}
    assert len(first)==48
    ctx=context()
    menu=eligible(ctx)
    fixed_in = {-b for _,b in ctx[0] if b<0}|{2}
    fixed_out = {-a for a,_ in ctx[0] if a<0}
    opt_in = {2*k for u,k,f in menu if f and k!=1}
    opt_out = {2*k for u,k,f in menu if not f}
    assert not (fixed_in&opt_in or fixed_out&opt_out)
    assert len(fixed_in)==7 and len(fixed_out)==6
    q_bound=min(len(opt_in),len(opt_out))
    assert q_bound==13 and max(fixed_in|fixed_out|opt_in|opt_out)==52
    phases=[]
    for t in range(61,69):
        # The owner keeps v when every tail/head congruence class either starts
        # above v, or differs from v modulo eight. Indices are actual low labels.
        def free_side(side):
            used={x for start in schedules[side] for x in range(t+start,t+16,8)}
            return set(range(1,t+16))-used
        so=free_side('tail');si=free_side('head')
        assert fixed_out|opt_out <= so and fixed_in|opt_in <= si
        assert all(x-t<first[(x-t)%48] for x in fixed_out|opt_out|fixed_in|opt_in)
        sizes={}
        for q in range(q_bound+1):
            out_amount=len(so)-len(fixed_out)-q
            in_amount=len(si)-len(fixed_in)-q
            assert out_amount==in_amount==t-5-q and 0<out_amount<=63
            sizes[q]=out_amount
        assert list(sizes.values())[:5]==previous['first_eight_directionally_available_phases'][t-61]['sizes_by_q0_to_q4']
        phases.append({'t':t,'raw_free_out':len(so),'raw_free_in':len(si),
                       'eligible_cap_low_out':sorted((fixed_out|opt_out)&so),
                       'eligible_cap_low_in':sorted((fixed_in|opt_in)&si),'fixed_under_lift':True,
                       'matching_sizes_by_pair_count':sizes})
    print(json.dumps({'owner_commit':previous['owner_commit'],'owner_directory':previous['owner_directory'],
          'owner_source_identities':previous['sources'],'prior_q0_to_4_receipt_sha256':digest(saved),
          'source':143,'sink':131,'fixed_in':sorted(fixed_in),'fixed_out':sorted(fixed_out),
          'optional_in':sorted(opt_in),'optional_out':sorted(opt_out),'q_menu_upper_bound':q_bound,
          'checked_lower_start':61,'phases':phases,'largest_matching':63,'lower_forests_generated':0,
          'assumptions':'Any degree-compatible cap using the stated low menu and q pairs. Separate opposite directions may use the same low label. Exact slot counting does not assert existence of any forest or completed upper cap.',
          'first_48_assembly_sizes':[258,305],'extra_finite_prefix':[129,257]},indent=2))


if __name__=='__main__':main()
