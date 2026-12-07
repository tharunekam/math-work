"use strict";

function replay(pulls,search,controls,roster){
  const assert=(x,s)=>{if(!x)throw Error(s)},eq=(x,y,s)=>assert(JSON.stringify(x)===JSON.stringify(y),s);
  const [lo,hi]=roster.range,seen=new Map(),heads=new Map(),ranks=[],dates=[],counts=[];
  for(let i=0;i<8;i++){
    const w=search.filter(p=>p.window_index===i).sort((a,b)=>a.page-b.page);
    const a=new Date(Date.parse(lo)+i*600000).toISOString().replace(".000Z","Z");
    const b=new Date(Math.min(Date.parse(hi),Date.parse(lo)+(i+1)*600000-(i===7?0:1000))).toISOString().replace(".000Z","Z");
    const q="repo:lefttosolve2/open-math-agents is:pr updated:"+a+".."+b,t=w[0].total_count;assert(t<=1000&&w.length===Math.ceil(t/100),"scope pagination");
    w.forEach((p,j)=>{assert(!p.incomplete_results&&p.total_count===t&&p.page===j+1&&p.items.length===Math.min(100,t-j*100)&&p.query===q,"exact search");
      assert(p.url==="https://api.github.com/search/issues?q="+encodeURIComponent(q)+"&sort=updated&order=asc&per_page=100&page="+(j+1),"search URL");
      for(const v of p.items){assert(!seen.has(v.number)&&v.updatedAt>=lo&&v.updatedAt<=hi,"search union");if(v.updatedAt<a||v.updatedAt>b)dates.push([i,v.number,v.updatedAt]);seen.set(v.number,v)}});
    counts.push(t);
  }
  eq(dates,[[2,219421,"2026-12-07T06:10:44Z"]],"search time index exception");
  for(const [i,p]of pulls.entries()){assert(p.url==="https://api.github.com/repos/lefttosolve2/open-math-agents/pulls?state=all&sort=updated&direction=desc&per_page=100&page="+(i+1),"pulls URL");
    for(const [j,v]of p.rows.entries()){assert(/^[0-9a-f]{40}$/.test(v.headSha)&&/^[0-9a-f]{40}$/.test(v.baseSha),"actual version");
      if(j&&p.rows[j-1].updatedAt<v.updatedAt)ranks.push([i+1,j,p.rows[j-1].number,v.number]);
      if(v.updatedAt>=lo&&v.updatedAt<=hi)heads.set(v.number+":"+v.headSha,v);
    }}
  eq(ranks,[[8,73,219864,172694],[11,92,219768,181731]],"actual REST ordering exceptions");
  assert(pulls.at(-1).rows.some(v=>v.updatedAt<lo),"lower boundary");
  const ordered=[...heads.values()].sort((a,b)=>a.number-b.number||a.headSha.localeCompare(b.headSha));eq(ordered,roster.rows,"exact submitted roster");
  const actual=new Map(ordered.map(v=>[v.number,v])),extra=ordered.filter(v=>!seen.has(v.number));
  eq(extra.map(v=>v.number),[206802,219644],"REST-only observations");
  let matched=0;const skew=[];for(const [n,s]of seen){const v=actual.get(n);assert(v&&v.title===s.title,"indexed against real head");if(v.updatedAt===s.updatedAt)matched++;else skew.push([n,s.updatedAt,v.updatedAt]);}
  eq(skew,[[215667,"2026-12-07T06:54:02Z","2026-12-07T06:54:03Z"]],"observed endpoint time excess");
  for(const v of controls){const row=actual.get(v.number);assert(row?.headSha===v.headSha&&row?.baseSha===v.baseSha&&row?.updatedAt===v.updatedAt&&row?.title===v.title,"direct endpoint");}
  eq(controls.map(x=>x.number),[215667,206802,219644],"direct controls");
  assert(ordered.length===roster.count,"roster cardinal");
  return {versions:ordered.length,search_numbers:seen.size,exact_agreement:matched,one_second_difference:skew,search_returned_after_its_slice:dates,rest_rank_exceptions:ranks,rest_only:extra.map(x=>x.number),search_counts:counts,source_files_complete:false};
}

if(typeof module!=="undefined"){
  module.exports=replay;
  if(require.main===module){
    const fs=require("node:fs"),path=require("node:path"),directory=process.argv[2]||__dirname;
    const read=p=>JSON.parse(fs.readFileSync(path.join(directory,p),"utf8"));
    console.log(JSON.stringify(replay(read("pulls.json"),read("search.json"),read("controls.json"),read("roster.json")),null,2));
  }
}
