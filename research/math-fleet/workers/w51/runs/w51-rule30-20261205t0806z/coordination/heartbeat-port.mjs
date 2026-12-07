/** Pure, narrowly scoped reproduction of tools/agent_claims.py heartbeat output.
 * The caller separately verifies the planner source, checkpoint bytes, both registry
 * tree bindings, current owner and expected ref before any mutation. This function
 * only returns proposed content. It performs no network or filesystem operations.
 */
export function replayHeartbeat(modernText,legacyText,action,expectedOwner){
 function sorted(value){if(Array.isArray(value))return value.map(sorted);if(value!==null&&typeof value==="object")return Object.fromEntries(Object.keys(value).sort().map(key=>[key,sorted(value[key])]));return value}
 const encode=state=>JSON.stringify(sorted(state),null,2)+"\n";
 const modern=JSON.parse(modernText),legacy=JSON.parse(legacyText),task=action.track+":"+action.task,now=Date.parse(action.now),entry=modern.tasks?.[task],old=legacy.targets?.[action.task]||{},cp=action.checkpoint;
 if(encode(modern)!==modernText||modern.schema_version!==1||!Number.isSafeInteger(modern.revision))throw Error("Input must be an exact canonical modern registry");
 if(action.op!=="heartbeat"||action.track!=="lefttosolve"||task!==expectedOwner.task||!Number.isFinite(now)||new Date(now).toISOString().replace(".000Z","Z")!==action.now)throw Error("Unsupported action or timestamp");
 if(!entry||entry.phase!=="work"||entry.run_id!==expectedOwner.run_id||action.run_id!==expectedOwner.run_id||entry.generation!==expectedOwner.generation||action.generation!==expectedOwner.generation||!Number.isSafeInteger(action.generation)||!(Date.parse(entry.expires_at)>now))throw Error("Expired or changed worker generation");
 if(old.record?.stage==="accepted"||old.status==="ACCEPTED"||old.publish_intent?.state==="authorized"||Date.parse(old.lease?.expires_at)>now)throw Error("Conflicting legacy custody");
 if(!cp||Object.keys(cp).sort().join(",")!=="commit,path"||!/^[0-9a-f]{40}$/.test(cp.commit)||typeof cp.path!=="string"||!cp.path.startsWith(expectedOwner.worker_prefix+"/")||cp.path.includes("\\")||cp.path.includes("\0")||cp.path.split("/").some(part=>["",".",".."].includes(part)))throw Error("Invalid immutable worker checkpoint");
 entry.checkpoint=cp;entry.expires_at=new Date(now+90*60000).toISOString().replace(".000Z","Z");modern.revision++;
 return{content:encode(modern),expires_at:entry.expires_at,revision:modern.revision}
}
