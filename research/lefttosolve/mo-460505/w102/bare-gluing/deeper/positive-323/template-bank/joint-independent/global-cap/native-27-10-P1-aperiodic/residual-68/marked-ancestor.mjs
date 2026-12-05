// A complete single-secondary check with a distinct all-marked-membership
// stage before physical saturation. All outcomes are conditional on fixed.
export function screenMarkedSecondary(g,physical,positive,rawRows,plane0,api) {
 const base=new Uint8Array(physical),N=g.N,mark=base.slice(2*N,3*N);
 const M=api.restrict(g,positive),r=api.survey(g,mark,plane0,M,true,[0],0)[0];
 if(r.conflict)return {scope:g.hosts.map(h=>[h.support,h.id]),kind:'mandatory marked contradiction',physical:r};
 for(const p of r.all_members)base[2*N+p]=1;
 const condition=Uint8Array.from(mark);for(const p of r.all_members)condition[p]=1;for(const p of r.all_exterior)condition[p]=2;
 const guesses=api.survey(g,condition,plane0,M,true),extra=guesses.filter(x=>x.conflict),newExt=[...r.all_exterior.filter(x=>mark[x]!==2),...extra.map(x=>x.assumption)];
 const marked={members:r.all_members,root_new_exterior:r.all_exterior.filter(x=>mark[x]!==2),assumptions_tested:guesses.length,disproved_points:extra.map(x=>x.assumption),rule_counts:extra.reduce((s,x)=>(s[x.conflict.type]=(s[x.conflict.type]||0)+1,s),{})};
 let prop;
 try{prop=api.propagate(g,base,M,[['new marked exteriors',newExt.map(x=>[2,x])]]);}
 catch(e){return {scope:g.hosts.map(h=>[h.support,h.id]),kind:'conditional incidence conflict pending independent replay',message:String(e),marked};}
 const full=api.complete(g,prop.statuses,M,rawRows,api),scope=g.hosts.map(h=>[h.support,h.id]);
 const pre={scope,marked,propagated_before_saturation:prop.out[0].steps.length,after_marked_input_sha256:api.hash(prop.statuses)};
 if(full.conflict)return {...pre,kind:'physical contradiction',proof:full.conflict};
 return {...pre,kind:'bounded projection',...full.summary};
}
