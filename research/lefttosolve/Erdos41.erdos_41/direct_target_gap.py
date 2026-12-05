"""Generate fourth-order signed-gap certificates using small reflected subtrees."""
from pathlib import Path
import sys
from generate_target_gap import certificate

NAME = 'TargetGapEightDirect'
NAMESPACE = 'Erdos41.' + NAME


def emit(stage, block=28, limit=80):
    nodes, root = certificate(8, 48, 4)
    sizes = []
    for _, _, children in nodes:
        sizes.append(1 + sum(sizes[j] for j in children))
    assert (len(nodes), sizes[root]) == (5183, 5314)
    selected = {}

    def select(i):
        if i in selected:
            return
        if sizes[i] > limit:
            for j in nodes[i][2]:
                select(j)
        selected[i] = True

    select(root)
    order = list(selected)
    previous = 'TargetGapFastEvaluator'
    modules = []
    for start in range(0, len(order), block):
        module = NAME + f'Part{start//block:03d}'
        lines = ['module', 'prelude', 'public import ' + previous, '',
                 '@[expose] public section', 'namespace ' + NAMESPACE,
                 'open TargetGapCertificate TargetGapEvaluator',
                 'set_option maxHeartbeats 0', 'set_option maxRecDepth 32768']
        if not start:
            lines.append('def config : Config := ⟨4*2^48,3^48,some 4⟩')
        for i in order[start:start+block]:
            (k,d,v,p,n,last), stop, children = nodes[i]
            state = f'⟨{k},{d},{v},{p},{n},{str(last).lower()}⟩'
            lines.extend(['', f'def s{i} : State := {state}'])
            if sizes[i] <= limit:
                lines.append(f'theorem c{i} : Certified config s{i} := sound config 38 {k} _ (by decide +kernel)')
                continue
            labels = ','.join(f's{j}' for j in children)
            lines.extend([f'theorem c{i} : Certified config s{i} := by',
                          f'  apply Certified.node s{i} {stop} [{labels}]',
                          '  · rfl', '  · intro u hu'])
            if len(children) == 1:
                lines.append(f'    exact (List.mem_singleton.mp hu).symm ▸ c{children[0]}')
            else:
                lines.extend(['    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu',
                              '    rcases hu with ' + '|'.join('eq' for _ in children)])
                lines.extend(f'    · exact eq.symm ▸ c{j}' for j in children)
        lines.extend(['end ' + NAMESPACE, ''])
        (stage / (module+'.lean')).write_text('\n'.join(lines))
        modules.append(module)
        previous = module
    lines = ['module', 'prelude', 'public import ' + previous, '', '@[expose] public section',
             'namespace ' + NAMESPACE, 'open TargetGapCertificate',
             f'theorem root : Certified config ⟨7,0,1,1,0,true⟩ := c{root}',
             'end ' + NAMESPACE, '#print axioms ' + NAMESPACE + '.root', '']
    (stage / (NAME+'.lean')).write_text('\n'.join(lines))
    return modules + [NAME]


if __name__ == '__main__':
    print('\n'.join(emit(Path(sys.argv[1]))))
