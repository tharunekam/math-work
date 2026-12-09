/* Independent replay of the emitted core-four observer rows and support masks. */
function auditCoreFourSupport(rowsSource, supportSource) {
  function assert(condition, message) {
    if (!condition) throw Error(message);
  }
  function vectorText(source, name) {
    const prefix = 'def ' + name + ' ';
    const line = source.split('\n').find(line => line.startsWith(prefix));
    assert(line !== undefined, 'Missing vector ' + name);
    const separator = line.indexOf(':=');
    assert(separator >= 0, 'Missing vector body ' + name);
    return line.slice(separator + 2).trim().replaceAll('!', '');
  }
  function vector(source, name) {
    return JSON.parse(vectorText(source, name));
  }
  function words(source, name) {
    return [...vectorText(source, name).matchAll(/0x[0-9a-f]+/g)]
      .map(match => BigInt(match[0]));
  }
  const targets = words(rowsSource, 'targetWord');
  const entries = words(rowsSource, 'entryWord');
  const choices = vector(rowsSource, 'choice');
  const mirrored = vector(rowsSource, 'mirrored');
  const profiles = vector(rowsSource, 'profiles');
  const generic = vector(rowsSource, 'generic');
  const core = vector(rowsSource, 'core');
  const pins = vector(rowsSource, 'pin');
  const colors = vector(rowsSource, 'colorPermutation');
  const positions = vector(supportSource, 'positions');
  const masks = words(supportSource, 'mask');
  assert(targets.length === 337 && entries.length === 653, 'Word dimensions');
  assert(choices.length === 653 && mirrored.length === 653 &&
    profiles.length === 653 && generic.length === 6, 'Entry dimensions');
  assert(core.length === 6 && core.every(row => row.length === 6), 'Core dimensions');
  assert(pins.join(',') === '0,1,3,2,5,4,6', 'Site permutation');
  assert(colors.join(',') === '0,2,1,4,3,5,6', 'Color permutation');
  assert(masks.length === 6 && positions.length === 6, 'Support dimensions');
  for (let omitted = 0; omitted < 6; omitted++) {
    const expected = [0,1,2,3,4,5].filter(site => site !== omitted);
    assert(positions[omitted].join(',') === expected.join(','), 'Omission positions');
  }
  function encode(values) {
    return values.reduce((code, digit) => 7 * code + digit, 0);
  }
  function decode(code, width) {
    const result = Array(width);
    for (let index = width - 1; index >= 0; index--) {
      result[index] = code % 7;
      code = Math.floor(code / 7);
    }
    assert(code === 0, 'Code overflow');
    return result;
  }
  function edgeIndex(i, j) {
    const lower = Math.min(i, j);
    const upper = Math.max(i, j);
    return lower * (13 - lower) / 2 + upper - lower - 1;
  }
  function label(word, i, j) {
    return Number((word >> (3n * BigInt(edgeIndex(i, j)))) & 7n);
  }
  let relabelingIdentities = 0;
  let joinedIdentities = 0;
  const genericCounts = Array(6).fill(0);
  const targetCounts = Array(337).fill(0);
  for (let entry = 0; entry < 653; entry++) {
    const selected = choices[entry];
    assert(Number.isInteger(selected) && selected >= 0 && selected < 337, 'Target range');
    assert(typeof mirrored[entry] === 'boolean', 'Mirror flag');
    assert(profiles[entry].length === 6 &&
      profiles[entry].every(value => Number.isInteger(value) && value >= 0 && value < 7),
      'Spoke range');
    targetCounts[selected]++;
    if (selected >= 331) {
      assert(profiles[entry].join(',') === generic[selected - 331].join(','),
        'Generic profile equality');
      genericCounts[selected - 331]++;
    }
    for (let i = 0; i < 7; i++) {
      for (let j = 0; j < 7; j++) {
        if (i === j) continue;
        const targetLabel = label(targets[selected], i, j);
        const siteI = mirrored[entry] ? pins[i] : i;
        const siteJ = mirrored[entry] ? pins[j] : j;
        const expectedLabel = mirrored[entry] ? colors[targetLabel] : targetLabel;
        assert(targetLabel < 7 && label(entries[entry], siteI, siteJ) === expectedLabel,
          'Relabeling disagreement at entry ' + entry);
        relabelingIdentities++;
        if (i < j) {
          const joined = j < 6 ? core[i][j] : profiles[entry][i];
          assert(label(entries[entry], i, j) === joined, 'Joined-profile disagreement');
          joinedIdentities++;
        }
      }
    }
  }
  assert(targetCounts.every(count => count > 0), 'Unused target word');
  const flags = masks.map(mask =>
    Array.from({length:16807}, (_, code) => ((mask >> BigInt(code)) & 1n) === 1n));
  for (let code = 0; code < 16807; code++) {
    assert(encode(decode(code, 5)) === code, 'Five-digit roundtrip');
  }
  const expectedProfiles = new Set(profiles.map(profile => profile.join('')));
  assert(expectedProfiles.size === 653, 'Duplicate retained profile');
  const supportedProfiles = [];
  const firstCounts = Array(7).fill(0);
  let withoutFresh = 0;
  for (let code = 0; code < 117649; code++) {
    const profile = decode(code, 6);
    const supported = positions.every((position, omitted) =>
      flags[omitted][encode(position.map(site => profile[site]))]);
    if (!supported) continue;
    if (!profile.includes(6)) withoutFresh++;
    const key = profile.join('');
    assert(expectedProfiles.has(key), 'Uncovered supported profile ' + key);
    supportedProfiles.push(key);
    firstCounts[profile[0]]++;
  }
  assert(supportedProfiles.length === 653 && new Set(supportedProfiles).size === 653,
    'Support coverage count');
  assert(withoutFresh === 0, 'Supported profile without the seventh color');
  return {
    directed_relabeling_identities: relabelingIdentities,
    joined_profile_identities: joinedIdentities,
    generic_profile_counts: genericCounts,
    target_words: targets.length,
    algebraic_target_words: 331,
    all_targets_used: true,
    five_digit_roundtrips: 16807,
    all_spoke_assignments: 117649,
    supported_profiles: supportedProfiles.length,
    supported_without_color_six: withoutFresh,
    first_digit_counts: firstCounts,
    support_rows_per_omitted_pin: flags.map(row => row.filter(Boolean).length),
    exact_support_coverage: true
  };
}
module.exports = { auditCoreFourSupport };
