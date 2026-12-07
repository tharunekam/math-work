function heartbeatContent(raw, legacyRaw, action, expectedPath) {
  function sortedJSON(value, depth = 0) {
    if (value === null || typeof value !== "object") return JSON.stringify(value);
    const array = Array.isArray(value);
    const entries = array
      ? value.map(item => sortedJSON(item, depth + 1))
      : Object.keys(value).sort().map(key =>
          JSON.stringify(key) + ": " + sortedJSON(value[key], depth + 1));
    const opening = array ? "[" : "{";
    const closing = array ? "]" : "}";
    if (!entries.length) return opening + closing;
    const indent = "  ".repeat(depth + 1);
    return opening + "\n" + indent + entries.join(",\n" + indent) +
      "\n" + "  ".repeat(depth) + closing;
  }
  const state = JSON.parse(raw);
  const legacy = JSON.parse(legacyRaw);
  const now = Date.parse(action.now);
  if (state.schema_version !== 1 || !Number.isInteger(state.revision) ||
      !state.tasks || !legacy.targets || action.op !== "heartbeat" ||
      action.track !== "lefttosolve" || !Number.isFinite(now)) {
    throw new Error("Unsupported heartbeat snapshot or action");
  }
  const previous = legacy.targets[action.task] || {};
  if (Date.parse(previous.lease?.expires_at) > now ||
      previous.publish_intent?.state === "authorized" ||
      previous.record?.stage === "accepted") {
    throw new Error("Legacy ownership or acceptance blocks this heartbeat");
  }
  const record = state.tasks["lefttosolve:" + action.task];
  const expiry = Date.parse(record?.expires_at);
  if (!record || record.run_id !== action.run_id ||
      record.generation !== action.generation || !Number.isFinite(expiry) ||
      expiry <= now || record.phase !== "work") {
    throw new Error("The live owned generation or phase differs");
  }
  const checkpoint = action.checkpoint;
  if (!checkpoint || Object.keys(checkpoint).sort().join(",") !== "commit,path" ||
      !/^[0-9a-f]{40}$/.test(checkpoint.commit) || checkpoint.path !== expectedPath) {
    throw new Error("The immutable worker checkpoint differs");
  }
  const before = JSON.parse(JSON.stringify(record));
  record.expires_at = new Date(now + 90 * 60000).toISOString().replace(".000Z", "Z");
  record.checkpoint = checkpoint;
  state.revision++;
  return {content: sortedJSON(state) + "\n", before, after: record, revision: state.revision};
}