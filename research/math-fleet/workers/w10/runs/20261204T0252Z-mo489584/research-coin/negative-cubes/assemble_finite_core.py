"""Assemble the MO489584 finite combinatorics input from hash-bound modules."""
from hashlib import sha256
from pathlib import Path

HERE = Path(__file__).resolve().parent
PARTS = (
    (HERE.parent / 'finite-cube/FiniteCube.lean', 'eb5677fee322a4376ac35e0adde31b0e1187dd7d00a47180fa486b81da11606b'),
    (HERE / 'NegativeCubes.lean', 'd5a7610542dd44733debfc5374368368961c1954d7a861a0f017ed04da427cd3'),
    (HERE / 'PositiveCube.lean', 'b942d15dcbf000b072c4007ffd6ee81efc7a95d31f6e892291fe86e43f0de81b'),
    (HERE / 'EqualSumFibers.lean', '5816ddcb5edf3d0dbff3b4fe3087b32016a869c9d488ac319ea7e3dc26154a12'),
    (HERE / 'NoBlocksBridge.lean', 'e52b3619860834d267a553a345aa37c056e9d9a1ed0627915383bf153f70115c'),
    (HERE / 'FiniteLayers.lean', 'e4636d1186f2ffc0a2b204d0e908946db5869b5faa7181f2b4c798ec1875d811'),
    (HERE / 'TaggedShadow.lean', 'd8ed52e1458e09ab7a2e400a06b1d2d39e45031de3a8b929ffe4bf82611cd37e'),
    (HERE / 'NatShadowAdapter.lean', '53e35bbcfdecfffa640ef1223160f5ee7e46d483e7a77fe7a303449ddd8ba549'),
    (HERE / 'PureBadLink.lean', '2e5027ada7223ce572df9033e06b380899596447ebf3d45476fdf52d59b56179'),
    (HERE / 'RichCubeChoice.lean', '33b5001bec27ac9bbebcf376720f7e43d07809103e88d913085414e6d64566e7'),
    (HERE / 'FiniteApplication.lean', 'c8ec473856169926e1dc4b8244d78f6c3f29d8da4d28b3142056c6aeb2fe35ae'),
    (HERE / 'IntegerScale.lean', 'd56d5ada9a39c1876dd92566c5d1b0fbd4ea01359ab244cf1714e198a5d8d7e0'),
    (HERE / 'UniformPartners.lean', 'd2cb67a7e7cea841b1cd5f4a9f61ef3bf1d566f05fc3c65af9bfee9b25e2c72c'),
    (HERE / 'PureCubeCount.lean', '9398555ecc24050374891f6e0d2367408da12e2af203ad39868eb74c8faa7fcb'),
    (HERE / 'GridScaleSuffix.lean', 'dce807e9688bb5f3ce13e7569d280a4ac979cb2cb420e173ddaf7fe013061d26'),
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
    if len(audits) != 32 or len(set(audits)) != len(audits):
        raise ValueError('Unexpected list of audit directives')
    target = HERE / 'FiniteCountCore.lean'
    target.write_bytes(combined)
    print(f'{target.name}: {len(combined)} bytes, SHA-256 {sha256(combined).hexdigest()}, {len(audits)} axiom audits')


if __name__ == '__main__':
    main()
