function plannedHeartbeat(raw, legacyRaw, action) {
  const digest = eval("(" + load("digest") + ")");
  const byteLength = text => unescape(encodeURIComponent(text)).length;
  const blob = text => digest("blob " + byteLength(text) + "\0" + text, "sha1");
  const encode = (value, level = 0) => {
    if (value === null || typeof value === "string" || typeof value === "boolean")
      return JSON.stringify(value);
    if (typeof value === "number") {
      if (!Number.isSafeInteger(value)) throw Error("non-integer registry number");
      return String(value);
    }
    const padding = "  ".repeat(level), deeper = padding + "  ";
    if (Array.isArray(value)) {
      if (!value.length) return "[]";
      return "[\n" + value.map(x => deeper + encode(x, level + 1)).join(",\n") + "\n" + padding + "]";
    }
    const keys = Object.keys(value).sort();
    if (!keys.every(key => /^[\x00-\x7f]*$/.test(key)))
      throw Error("non-ASCII registry key requires original Python serialization");
    if (!keys.length) return "{}";
    return "{\n" + keys.map(key => deeper + JSON.stringify(key) + ": " + encode(value[key], level + 1)).join(",\n") + "\n" + padding + "}";
  };
  const state = JSON.parse(raw), legacy = JSON.parse(legacyRaw);
  if (state.schema_version !== 1 || !Number.isSafeInteger(state.revision)
      || !state.tasks || Array.isArray(state.tasks)) throw Error("unsupported registry");
  const key = "lefttosolve:Erdos687.erdos_687.parts.iii";
  if (action.op !== "heartbeat" || action.track !== "lefttosolve"
      || action.task !== "Erdos687.erdos_687.parts.iii"
      || action.run_id !== "w843-erdos687-jacobsthal" || action.generation !== 5)
    throw Error("the helper only renews the existing W843 generation");
  if (!/^\d{4}-\d\d-\d\dT\d\d:\d\d:\d\dZ$/.test(action.now))
    throw Error("timestamp must have exact whole UTC seconds");
  const now = Date.parse(action.now);
  if (!Number.isFinite(now)) throw Error("invalid timestamp");
  const old = legacy.targets?.[action.task] ?? {};
  if (Date.parse(old.lease?.expires_at) > now || old.publish_intent?.state === "authorized"
      || old.record?.stage === "accepted") throw Error("legacy custody blocks heartbeat");
  const record = state.tasks[key];
  if (!record || record.run_id !== action.run_id || record.generation !== 5
      || record.phase !== "work" || !(Date.parse(record.expires_at) > now))
    throw Error("live ownership or phase changed");
  const cp = action.checkpoint;
  if (!cp || Object.keys(cp).sort().join(",") !== "commit,path"
      || !/^[0-9a-f]{40}$/.test(cp.commit) || typeof cp.path !== "string"
      || cp.path.includes("\\") || cp.path.includes("\0")
      || cp.path.split("/").some(part => ["", ".", ".."].includes(part)))
    throw Error("invalid immutable checkpoint");
  record.checkpoint = cp;
  record.expires_at = new Date(now + 90 * 60 * 1000).toISOString().replace(".000Z", "Z");
  state.revision += 1;
  const content = encode(state) + "\n";
  return {content, new_blob: blob(content), revision: state.revision,
    task: key, generation: 5, run_id: record.run_id, phase: record.phase,
    checkpoint: record.checkpoint, opened_at: record.opened_at,
    expires_at: record.expires_at, status: "heartbeat", changed: true};
}
