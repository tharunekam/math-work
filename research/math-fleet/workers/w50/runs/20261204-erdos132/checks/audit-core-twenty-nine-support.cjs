/* Exact replay of the emitted observer rows and support masks. */

function auditCoreTwentyNineSupport(rowsSource, supportSource) {
  function assert(condition, message) { if (!condition) throw Error(message); }
  function definition(source, name, nextName) {
    const start = source.indexOf('def ' + name + ' ');
    assert(start >= 0, 'Missing definition ' + name);
    const body = source.indexOf(':=', start) + 2;
    const end = source.indexOf('\ndef ' + nextName + ' ', body);
    assert(end >= body, 'Missing boundary after ' + name);
    return source.slice(body, end).trim();
  }
  function vector(source, name, nextName) {
    return JSON.parse(definition(source, name, nextName).replaceAll('!', ''));
  }
  const targets = [...definition(rowsSource, 'targetWord', 'entryWord').matchAll(/0x[0-9a-f]+/g)].map(match => BigInt(match[0]));
  const entries = [...definition(rowsSource, 'entryWord', 'choice').matchAll(/0x[0-9a-f]+/g)].map(match => BigInt(match[0]));
  const choices = vector(rowsSource, 'choice', 'mirrored');
  const mirrored = vector(rowsSource, 'mirrored', 'targets');
  const profiles = vector(rowsSource, 'profiles', 'core');
  const core = vector(rowsSource, 'core', 'joined');
  const positions = vector(supportSource, 'positions', 'mask');
  const masks = [...definition(supportSource, 'mask', 'table').matchAll(/0x[0-9a-f]+/g)].map(match => BigInt(match[0]));
  assert(targets.length === 141 && entries.length === 208 && choices.length === 208 &&
    mirrored.length === 208 && profiles.length === 208, 'Row dimensions');
  assert(masks.length === 6 && positions.length === 6, 'Support dimensions');
  for (let omitted = 0; omitted < 6; omitted++) {
    assert(positions[omitted].join(',') === [0,1,2,3,4,5].filter(i => i !== omitted).join(','),
      'Support omission positions');
  }
  function encode(values) { return values.reduce((code, digit) => 7 * code + digit, 0); }
  function decode(code, width) {
    const digits = Array(width);
    for (let index = width - 1; index >= 0; index--) { digits[index] = code % 7; code = Math.floor(code / 7); }
    assert(code === 0, 'Code overflow');
    return digits;
  }
  function edgeIndex(i, j) {
    const lower = Math.min(i, j), upper = Math.max(i, j);
    return lower * (13 - lower) / 2 + upper - lower - 1;
  }
  function label(word, i, j) {
    return Number((word >> (3n * BigInt(edgeIndex(i, j)))) & 7n);
  }
  const permutation = [0,2,1,4,3,5,6];
  let relabelingIdentities = 0, profileIdentities = 0;
  for (let entry = 0; entry < 208; entry++) {
    assert(choices[entry] >= 0 && choices[entry] < 141, 'Target choice range');
    assert(profiles[entry].length === 6 && profiles[entry].every(value => value >= 0 && value < 7),
      'Spoke label range');
    for (let i = 0; i < 7; i++) {
      for (let j = 0; j < 7; j++) {
        if (i === j) continue;
        const siteI = mirrored[entry] ? permutation[i] : i;
        const siteJ = mirrored[entry] ? permutation[j] : j;
        assert(label(entries[entry], siteI, siteJ) === label(targets[choices[entry]], i, j),
          'Relabeling failed at entry ' + entry);
        relabelingIdentities++;
        if (i < j) {
          const joined = j < 6 ? core[i][j] : profiles[entry][i];
          assert(label(entries[entry], i, j) === joined, 'Joined profile disagreement');
          profileIdentities++;
        }
      }
    }
  }
  const flags = masks.map(mask => Array.from({length:16807}, (_, code) =>
    ((mask >> BigInt(code)) & 1n) === 1n));
  for (let code = 0; code < 16807; code++) assert(encode(decode(code, 5)) === code, 'Five-digit roundtrip');
  const expected = new Set(profiles.map(profile => profile.join('')));
  assert(expected.size === 208, 'Repeated retained profile');
  const accepted = [];
  const firstCounts = Array(7).fill(0);
  let acceptedWithoutFresh = 0;
  for (let code = 0; code < 117649; code++) {
    const profile = decode(code, 6);
    const supported = positions.every((position, omitted) =>
      flags[omitted][encode(position.map(i => profile[i]))]);
    if (!supported) continue;
    if (!profile.includes(6)) { acceptedWithoutFresh++; continue; }
    const key = profile.join('');
    assert(expected.has(key), 'Uncovered supported profile ' + key);
    accepted.push(key);
    firstCounts[profile[0]]++;
  }
  assert(accepted.length === 208 && new Set(accepted).size === 208, 'Support coverage count');
  return {
    relabeling_identities: relabelingIdentities,
    joined_profile_identities: profileIdentities,
    five_digit_roundtrips: 16807,
    spoke_assignments: 117649,
    retained_fresh_profiles: accepted.length,
    first_digit_counts: firstCounts,
    supported_profiles_without_color_six: acceptedWithoutFresh,
    support_rows_per_omitted_pin: flags.map(row => row.filter(Boolean).length),
    all_relabelings_valid: true, all_joined_profiles_valid: true,
    exact_support_coverage: true
  };
}

module.exports = { auditCoreTwentyNineSupport };
