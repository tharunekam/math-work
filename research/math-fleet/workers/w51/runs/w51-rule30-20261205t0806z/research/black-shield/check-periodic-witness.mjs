function auditPeriodicWitness() {
  const word = 6493990551551n;
  const periods = [51, 52, 53, 64, 127, 512];
  let updates = 0;
  for (const period of periods) {
    let first = 0n;
    let second = 64755n;
    for (let time = 0; time < 2 * period + 60; time++) {
      const driver = (word >> BigInt(time % period)) & 1n;
      const repeated = (word >> BigInt((time + period) % period)) & 1n;
      if (driver !== repeated) throw Error("Driver period failed");
      if (time < 35 && driver !== 1n) throw Error("Black interval failed");
      if (time === 35 && driver !== 0n) throw Error("White endpoint failed");
      if (time >= 35 && time < 51 && (first & 1n) !== (second & 1n)) {
        throw Error("The sixteen equal readings were lost");
      }
      if (time === 51 && ((first & 1n) !== 0n || (second & 1n) !== 1n)) {
        throw Error("The next reading failed to differ");
      }
      first = (2n * first + driver) ^ (first | (first >> 1n));
      second = (2n * second + driver) ^ (second | (second >> 1n));
      updates += 2;
    }
  }
  return {periods, independent_eastern_updates: updates,
    driver_period: "every P at least 51",
    source: "W51PeriodicDriverWitness.lean",
    support: "unrestricted reconstructed western initial data",
    construction: "standard Rule 30 left-permutivity",
    finite_prefix: "reuses W51CommonDriverWitness through the first 51 updates",
    kernel_verified: false, root_proved: false};
}
console.log(JSON.stringify(auditPeriodicWitness(), null, 2));
