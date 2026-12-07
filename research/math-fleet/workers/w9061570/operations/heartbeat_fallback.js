function heartbeatPlan(snapshot, legacySnapshot, action, hashText) {
  const gitSha = /^[0-9a-f]{40}$/;
  const isGitSha = value => typeof value === "string" && value.length === 40 && gitSha.test(value);
  const slug = /^[a-z0-9]+(?:[.-][a-z0-9]+)*$/;
  const catalog = /^[A-Za-z0-9][A-Za-z0-9._-]*$/;
  const utf8Length = text => unescape(encodeURIComponent(text)).length;
  const blob = text => hashText("blob " + utf8Length(text) + "\0" + text);
  const readSnapshot = value => {
    if (typeof value.raw !== "string" || !isGitSha(value.head) || blob(value.raw) !== value.blob) {
      throw Error("the registry snapshot does not match its Git object IDs");
    }
    return JSON.parse(value.raw);
  };
  const identifier = (value, pattern) => {
    if (typeof value !== "string" || value.length === 0 || value.length > 180 || !(pattern.exec(value)?.[0] === value)) {
      throw Error("invalid identifier");
    }
    return value;
  };
  const time = value => {
    const pattern = /^(\d{4})-(\d{2})-(\d{2})T(\d{2}):(\d{2}):(\d{2})(?:\.(\d{1,6}))?(Z|[+-]\d{2}:\d{2})$/;
    const match = typeof value === "string" ? pattern.exec(value) : null;
    if (!match || match[0] !== value) throw Error("unsupported or non-zoned timestamp");
    const [year,month,day,hour,minute,second] = match.slice(1,7).map(Number);
    const days = [31,(year%4===0 && (year%100!==0 || year%400===0))?29:28,31,30,31,30,31,31,30,31,30,31];
    if (year<1 || month<1 || month>12 || day<1 || day>days[month-1] ||
        hour>23 || minute>59 || second>59) throw Error("invalid calendar timestamp");
    const zone = match[8];
    if (zone !== "Z" && (Number(zone.slice(1,3))>23 || Number(zone.slice(4,6))>59)) throw Error("invalid time zone");
    const milliseconds = Date.parse(value.slice(0,19)+zone);
    if (!Number.isFinite(milliseconds)) throw Error("invalid timestamp");
    return BigInt(milliseconds)*1000n + BigInt((match[7] || "").padEnd(6,"0") || "0");
  };
  const legacyMapping = value => {
    const falseValue = value == null || value === false || value === 0 || value === "" ||
      (Array.isArray(value) && value.length===0);
    if (falseValue) return {};
    if (Array.isArray(value) || typeof value !== "object") throw Error("invalid legacy mapping");
    return value;
  };
  const live = (expiry, now) => expiry !== null && expiry !== undefined && time(expiry) > now;
  const state = readSnapshot(snapshot);
  if (state.schema_version !== 1 || !Number.isSafeInteger(state.revision) ||
      !state.tasks || Array.isArray(state.tasks) || typeof state.tasks !== "object") {
    throw Error("unsupported agent operations registry");
  }
  if (action.track !== "lefttosolve" || action.op !== "heartbeat") {
    throw Error("this exact evaluator only handles the Left to Solve heartbeat branch");
  }
  const runId = identifier(action.run_id, slug);
  const target = identifier(action.task, catalog);
  const now = time(action.now);
  if (now % 1000000n !== 0n) throw Error("use an exact whole-second timestamp");
  const legacy = readSnapshot(legacySnapshot).targets;
  if (!legacy || Array.isArray(legacy) || typeof legacy !== "object") throw Error("invalid legacy targets");
  const result = {expected_head:snapshot.head, expected_blob:snapshot.blob,
    revision:state.revision, changed:false, legacy_head:legacySnapshot.head,
    task:"lefttosolve:" + target};
  const earlier = legacyMapping(legacy[target]);
  if (live(legacyMapping(earlier.lease).expires_at, now) ||
      legacyMapping(earlier.publish_intent).state === "authorized") return {...result,status:"legacy_owned"};
  if (legacyMapping(earlier.record).stage === "accepted") return {...result,status:"legacy_accepted"};
  const record = state.tasks[result.task];
  if (!record) throw Error("claim the task before recording progress");
  if (!live(record.expires_at,now) || record.run_id !== runId ||
      !Number.isSafeInteger(action.generation) || action.generation !== record.generation) {
    throw Error("the run does not hold this task at the supplied generation");
  }
  if (Object.hasOwn(action,"checkpoint")) {
    const cp = action.checkpoint;
    if (!cp || Array.isArray(cp) || Object.keys(cp).sort().join(",") !== "commit,path" ||
        !isGitSha(cp.commit) ||
        typeof cp.path !== "string" || cp.path.includes("\\") || cp.path.includes("\0") ||
        cp.path.split("/").some(x=>x==="" || x==="." || x==="..")) {
      throw Error("invalid checkpoint");
    }
    record.checkpoint = cp;
  }
  record.expires_at = new Date(Number(now / 1000n) + 90*60000).toISOString().replace(".000Z","Z");
  state.revision++;
  const ordered = value => {
    if (Array.isArray(value)) return value.map(ordered);
    if (value && typeof value === "object") return Object.fromEntries(Object.keys(value).sort().map(k=>[k,ordered(value[k])]));
    if (typeof value === "number" && !Number.isSafeInteger(value)) throw Error("unsupported non-integer registry number");
    return value;
  };
  const content = JSON.stringify(ordered(state),null,2)+"\n";
  return {...result,generation:record.generation,phase:record.phase,
    checkpoint:record.checkpoint ?? null,run_id:record.run_id,
    expires_at:record.expires_at,opened_at:record.opened_at,
    ...(record.support ? {support:record.support} : {}),changed:true,
    status:"heartbeat",revision:state.revision,new_blob:blob(content),content};
}
