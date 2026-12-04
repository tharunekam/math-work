"""Assemble the MO489584 finite combinatorics input from hash-bound modules."""
from hashlib import sha256
from pathlib import Path

HERE = Path(__file__).resolve().parent
PARTS = (
    (HERE.parent / 'finite-cube/FiniteCube.lean', 'eb5677fee322a4376ac35e0adde31b0e1187dd7d00a47180fa486b81da11606b'),
    (HERE / 'NegativeCubes.lean', 'd5a7610542dd44733debfc5374368368961c1954d7a861a0f017ed04da427cd3'),
    (HERE / 'PositiveCube.lean', 'b942d15dcbf000b072c4007ffd6ee81efc7a95d31f6e892291fe86e43f0de81b'),
    (HERE / 'EqualSumFibers.lean', '164343b9ca45b45a51d10d625b640c267b6de16308c1dab300bdcb96bb4bce92'),
    (HERE / 'NoBlocksBridge.lean', '76017b2daec68d89e4a3330c21251ceb2654741a537bab8948e07d66811ff6d1'),
    (HERE / 'FiniteLayers.lean', '2b4e6aa602d1cac92b19b9ce3986cf7c9130cd4aede3c105a6d6fdbc95001bfa'),
    (HERE / 'TaggedShadow.lean', '220f5da25493ee3876c186d45e819142e161c1573f2d9bd1a7299fa5ec7b595c'),
    (HERE / 'NatShadowAdapter.lean', '53e35bbcfdecfffa640ef1223160f5ee7e46d483e7a77fe7a303449ddd8ba549'),
)
IMPORT = b'import Mathlib\n\n'
NAMESPACE = b'namespace OMA.CoinCube489584\n\nopen OMA.S_mo_489584\n\n'


def main():
    parts = []
    for source, digest in PARTS:
        data = source.read_bytes()
        if sha256(data).hexdigest() != digest:
            raise ValueError(f'Input digest mismatch at {source.name}')
        parts.append(data)

    expected_common = parts[0].split(b'/-- Low payments on the subsets', 1)[0]
    negative_prefix, separator, negative_body = parts[1].partition(b'private theorem multiset_sum_eq_finset')
    if expected_common != negative_prefix or not separator:
        raise ValueError('Canonical IsRep/UniqueSSR and Low prefix differs')
    parts[1] = NAMESPACE + separator + negative_body
    combined = parts[0] + b'\n' + b'\n'.join(p.removeprefix(IMPORT) for p in parts[1:])
    if combined.count(IMPORT) != 1 or combined.count(b'def IsRep ') != 1 or combined.count(b'def UniqueSSR ') != 1 or combined.count(b'def Low ') != 1:
        raise ValueError('Unexpected import or foundational-definition count')
    audits = [line for line in combined.splitlines() if line.startswith(b'#print axioms ')]
    if len(audits) != 15 or len(set(audits)) != len(audits):
        raise ValueError('Unexpected list of audit directives')
    target = HERE / 'FiniteCountCore.lean'
    target.write_bytes(combined)
    print(f'{target.name}: {len(combined)} bytes, SHA-256 {sha256(combined).hexdigest()}, {len(audits)} axiom audits')


if __name__ == '__main__':
    main()
