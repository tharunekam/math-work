"""Read the actual reservation and evidence state of specimen 323, second host 1392."""
import argparse
from datetime import datetime, timezone
from hashlib import sha256
import json
from pathlib import Path

PARENT = '3faa163bb92e58c7d12bde071a6a0d5ebf00ac8941bb76550707fe795fe0a9e7'


def need(ok, why):
    if not ok:
        raise ValueError(why)


def read(path):
    return json.loads(path.read_bytes())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--checkpoint-directory', required=True, type=Path)
    parser.add_argument('--reservation-directory', required=True, type=Path)
    args = parser.parse_args()
    scope = args.checkpoint_directory.parent
    previous = read(scope / 'third-orbit-through-1177.json')
    need(previous['parent_node'] == PARENT and previous['signed_orbit_size'] == 2820 and
         [r[0] for r in previous['prior_orbit_rows']] == list(range(1,1178)), 'Incorrect initial 1,177 cases')
    done = set(range(1,1178))
    unresolved = {}
    deferred = set()
    for row in previous['prior_orbit_rows']:
        if row[5] == 'passed both bounded screens':
            unresolved[row[0]] = previous['input_hosts'][-1]
        elif row[5] == 'deferred geometry limit':
            deferred.add(row[0])
    for path in sorted(args.checkpoint_directory.glob('cases-*.json')):
        report = read(path)
        a, b = report['first_case'], report['last_case']
        ids = set(range(a,b+1))
        need(report['parent_sha256'] == PARENT and report['third_orbit'] == 23 and
             [r['case'] for r in report['rows']] == list(range(a,b+1)), 'Wrong or incomplete slice')
        if 1 <= a == b <= 1177:
            deferred.discard(a)
        else:
            need(1178 <= a <= b <= 2820 and not ids & done, 'Overlapping or wrong signed ranges')
            done.update(ids)
        for r in report['rows']:
            if r['classification'] == 'DEFERRED_GEOMETRY':
                deferred.add(r['case'])
            if r['classification'] == 'SURVIVES_BOUNDED_SCREENS':
                unresolved[r['case']] = r['host']

    direct = set()
    fourth = set()
    for path in [scope / 'fourth-completion.json', *sorted((scope / 'fourth-completions').glob('*.json'))]:
        if not path.exists():
            continue
        r = read(path)
        if r.get('fixed_third_host_excluded') is not True or r.get('geometric_survivors') != 0:
            continue
        case = r.get('third_host_case', 1177)
        if 'parent_geometry' in r:
            direct.add(case)
        else:
            fourth.add(case)
        unresolved.pop(case, None)
        deferred.discard(case)

    root = scope / 'closed-subtree.json'
    closed = False
    recursively_closed = set()
    if root.exists():
        proof = read(root)
        need(proof['sample'] == 323 and proof['root_prefix_sha256'] == PARENT and
             proof['complete_conditionally_excluded_subtree'] is True and proof['ambient_completion_proved'] is False and
             proof['all_compulsory_orbits_and_signs_reconstructed'] is True, 'Incorrect subtree closure')
        matching = [n for n in proof['expanded_nodes'] if n['prefix_sha256'] == PARENT]
        need(len(matching) == 1 and matching[0]['signed_cases'] == 2820 and done == set(range(1,2821)),
             'Complete signed corpus not available')
        canon = scope / 'canonical-third.json'
        need(sha256(canon.read_bytes()).hexdigest() == proof['evidence_sha256']['receipts/' + PARENT + '.json'],
             'Signed corpus does not match the replayed subtree')
        recursively_closed = set(unresolved) | deferred
        unresolved.clear()
        deferred.clear()
        closed = True

    occupied = set()
    fourth_leases = {}
    deeper_leases = []
    now = datetime.now(timezone.utc)
    for path in sorted(args.reservation_directory.glob('*.json')):
        lease = read(path)
        if (lease.get('status') != 'ACTIVE' or lease.get('sample') != 323 or lease.get('second_host_case') != 1392 or
                datetime.fromisoformat(lease['expires_utc'].replace('Z','+00:00')) <= now):
            continue
        if lease.get('fourth_host_case'):
            deeper_leases.append({'third_case':lease['third_host_case'],'fourth_case':lease['fourth_host_case'],
                                 'orbit':lease['orbit'],'signed_range':[lease['first_case'],lease['last_case']]})
        elif lease.get('third_host_cases'):
            for case in lease['third_host_cases']:
                fourth_leases[str(case)] = 'entire minimum orbit'
        elif lease.get('third_host_case'):
            fourth_leases[str(lease['third_host_case'])] = [lease['orbit'],lease['first_case'],lease['last_case']]
        elif lease.get('orbit') == 23:
            ids = set(range(lease['first_case'],lease['last_case']+1))
            need(not ids & occupied, 'Overlapping active third-orbit reservations')
            occupied.update(ids)

    remaining = sorted(set(range(1178,2821)) - done - occupied)
    next_range = None
    if remaining:
        head = remaining[0]
        tail = head
        while tail+1 in remaining and tail<head+63:
            tail+=1
        next_range = [head,tail]
    print(json.dumps({'sample':323,'first_host_case':3,'second_host_case':1392,'third_orbit':23,'signed_total':2820,
                      'proven_closed_two_host_subtree':closed,
                      'third_cases_with_exhausted_excluding_fourth_orbit':sorted(fourth),
                      'third_cases_closed_by_direct_parent_obstruction':sorted(direct),
                      'third_cases_closed_through_deeper_nodes':sorted(recursively_closed),
                      'active_fourth_orbit_ranges':fourth_leases,'active_deeper_ranges':deeper_leases,
                      'third_hull_followups':sorted(deferred),'surviving_third_hosts_awaiting_further_work':unresolved,
                      'new_case_ids_remaining':len(remaining),'next_unreserved_inclusive_range':next_range},sort_keys=True))


if __name__=='__main__':
    main()
