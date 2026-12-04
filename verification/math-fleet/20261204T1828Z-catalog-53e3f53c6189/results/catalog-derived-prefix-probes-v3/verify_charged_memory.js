function verifyChargedMemory(receipt,request,artifactValidation){
 const mode="cgroup_v2_memory_current_bytes",guard=6041600000,hard=6442450944;
 const canonical=x=>JSON.stringify(x&&typeof x==="object"&&!Array.isArray(x)?Object.fromEntries(Object.keys(x).sort().map(k=>[k,JSON.parse(canonical(x[k]))])):Array.isArray(x)?x.map(v=>JSON.parse(canonical(v))):x);
 const int=x=>Number.isSafeInteger(x)&&x>=0;
 const policy=request.resource_policy||{},ledger=receipt.compile_ledger||{},validation=receipt.cgroup_memory_validation||{};
 const modules=Array.isArray(ledger.modules)?ledger.modules:[],rows=modules.concat(ledger.audit?[ledger.audit]:[]);
 const names=request.modules.map(m=>m.name);
 const events=s=>{if(typeof s!=="string")return null;const out={};for(const line of s.trim().split("\n")){const m=line.match(/^([A-Za-z_]+) ([0-9]+)$/);if(!m||Object.hasOwn(out,m[1]))return null;out[m[1]]=Number(m[2]);if(!int(out[m[1]]))return null;}return ["low","high","max","oom","oom_kill"].every(k=>Object.hasOwn(out,k))?out:null;};
 const rowChecks=rows.map(row=>{
  const peak=row.cgroup_memory_current_max_sampled_bytes,before=row.cgroup_memory_current_bytes_before,after=row.cgroup_memory_current_bytes_after;
  const eb=events(row.cgroup_memory_events_before),ea=events(row.cgroup_memory_events_after);
  const cap=row.module==="A214294IndependentHelperAudit"?policy.audit_reserve_seconds:policy.module_seconds?.[row.module];
  const gates={
   successful_fresh_compile:row.kernel_compile_success===true&&row.exit_code===0&&row.stopped_for===null&&row.fresh_compile_invoked===true,
   exact_memory_contract:row.memory_guard_mode===mode&&row.charged_memory_abort_kib===5900000&&row.charged_memory_abort_bytes===guard&&row.cgroup_memory_max_bytes===hard&&row.process_rss_guard_enabled===false,
   required_samples:int(row.charged_memory_sample_count)&&row.charged_memory_sample_count>=2&&row.charged_memory_measurements_valid===true&&row.charged_memory_measurement_error===null,
   bounded_charged_measurements:[before,after,peak].every(v=>int(v)&&v>0&&v<=guard)&&peak>=before&&peak>=after,
   no_new_oom:eb!==null&&ea!==null&&ea.oom===eb.oom&&ea.oom_kill===eb.oom_kill&&(ea.oom_group_kill??0)===(eb.oom_group_kill??0),
   configured_time_cap:typeof cap==="number"&&row.configured_cap_seconds===cap&&row.timeout_seconds>0&&row.timeout_seconds<=cap&&row.elapsed_seconds>=0&&row.elapsed_seconds<=row.timeout_seconds+3,
   one_lean_thread:Array.isArray(row.command)&&row.command.includes("-j1")
  };
  return {module:row.module,passed:Object.values(gates).every(Boolean),gates,elapsed_seconds:row.elapsed_seconds,charged_peak_sampled_bytes:peak,process_peak_rss_kib:row.peak_rss_kib,process_peak_rss_anon_kib:row.sampled_peak_rss_anon_kib};
 });
 const membership=validation.proc_self_cgroup, mount=validation.cgroup2_mountinfo;
 const mountParts=typeof mount==="string"?mount.split(" - "):[];
 const beforeMount=mountParts[0]?.split(" ")||[],afterMount=mountParts[1]?.split(" ")||[];
 const gates={
   exact_request_contract:policy.memory_guard_mode===mode&&policy.charged_memory_abort_bytes===guard&&policy.expected_cgroup_memory_max_bytes===hard&&policy.required_memory_measurement_fail_closed===true&&policy.process_rss_guard_enabled===false&&policy.parallel_compiles===1&&policy.cpus===2&&policy.lean_threads===1&&policy.memory==="6g",
   private_namespace_validated:validation.validated===true&&validation.mode===mode&&validation.cgroup_namespace==="private"&&typeof membership==="string"&&membership.trim()==="0::/"&&validation.cgroup_path==="/sys/fs/cgroup"&&beforeMount[3]==="/"&&beforeMount[4]==="/sys/fs/cgroup"&&afterMount[0]==="cgroup2",
   exact_hard_and_soft_limits:validation.unit==="bytes"&&validation.memory_max_bytes===hard&&validation.charged_memory_abort_bytes===guard&&validation.charged_memory_abort_kib===5900000&&validation.measurement_fallback===false,
   artifact_validation_matches_receipt:canonical(artifactValidation)===canonical(validation),
   complete_ordered_module_inventory:modules.length===names.length&&modules.every((r,i)=>r.module===names[i])&&ledger.audit?.module==="A214294IndependentHelperAudit",
   every_compile_has_valid_required_measurements:rowChecks.length===names.length+1&&rowChecks.every(r=>r.passed),
   pilot_measurement_gate:!request.pilot_modules||receipt.pilot_charged_memory_measurements_passed===true,
   observed_serial_compilation:rows.every((r,i)=>i===0||Date.parse(r.started_utc)+10>=Date.parse(rows[i-1].started_utc)+rows[i-1].elapsed_seconds*1000)
 };
 return {kind:"independent_charged_memory_resource_readback",passed:Object.values(gates).every(Boolean),gates,failed_gates:Object.entries(gates).filter(([k,v])=>!v).map(([k])=>k),scope:"Additional resource validation after exact receipt and complete artifact verification",unit:"bytes",guard_bytes:guard,hard_limit_bytes:hard,serial_observation_tolerance_ms:10,peak_charged_sampled_bytes:Math.max(...rowChecks.map(r=>r.charged_peak_sampled_bytes)),rows:rowChecks,official_checked:false,full_root_accepted:false,publication_ready:false};
}
