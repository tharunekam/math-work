"use strict";
function replay(pulls,search,controls,roster){
 const req=(a,s)=>{if(!a)throw Error(s)},eq=(a,b,s)=>req(JSON.stringify(a)===JSON.stringify(b),s),nul=x=>/^[0-9a-f]{40}$/.test(x);
 const [lo,hi]=roster.range,start=Date.parse(lo),stop=Date.parse(hi),inc=30*60000,dates=t=>new Date(t).toISOString().replace(".000Z","Z");
 const found=new Map(),seen=new Map(),late=[],ranks=[];
 for(let t=start,i=0;t<=stop;t+=inc,i++){
  const a=dates(t),b=dates(Math.min(stop,t+inc-1000)),query="repo:lefttosolve2/open-math-agents is:pr updated:"+a+".."+b;
  const w=search.filter(v=>v.window_index===i).sort((x,y)=>x.page-y.page),n=w[0]?.total_count;
  req(n>0&&n<=1000&&w.length===Math.ceil(n/100),"Search interval pagination");
  w.forEach((p,j)=>{req(p.query===query&&p.url==="https://api.github.com/search/issues?q="+encodeURIComponent(query)+"&sort=updated&order=asc&per_page=100&page="+(j+1)&&p.page===j+1&&!p.incomplete_results&&p.total_count===n&&p.items.length===Math.min(100,n-100*j),"Search endpoint");
   for(const row of p.items){req(!seen.has(row.number)&&row.updatedAt>=lo&&row.updatedAt<=hi,"Unexpected or repeated search row");seen.set(row.number,row);if(row.updatedAt<a||row.updatedAt>b)late.push([row.number,row.updatedAt,a,b]);}});
 }
 for(const[i,p]of pulls.entries()){
  req(p.page===i+1&&p.url==="https://api.github.com/repos/lefttosolve2/open-math-agents/pulls?state=all&sort=updated&direction=desc&per_page=100&page="+(i+1)&&p.rows.length===100,"Missing original REST page");
  for(const[j,row]of p.rows.entries()){req(nul(row.baseSha)&&nul(row.headSha),"Unpinned original version");if(j&&p.rows[j-1].updatedAt<row.updatedAt)ranks.push([p.page,j,p.rows[j-1].number,row.number]);
   if(row.updatedAt>=lo&&row.updatedAt<=hi)found.set(row.number+":"+row.headSha,row);}
 }
 req(pulls.at(-1).rows.some(r=>r.updatedAt<lo),"Missing lower boundary");
 const order=[...found.values()].sort((a,b)=>a.number-b.number||a.headSha.localeCompare(b.headSha));
 req(order.length===roster.count&&new Set(order.map(v=>v.number)).size===roster.count,"Different roster count");eq(order,roster.rows,"Recorded roster differs");
 const byNum=new Map(order.map(r=>[r.number,r])),restOnly=order.filter(r=>!seen.has(r.number)).map(r=>r.number).sort((a,b)=>a-b),skew=[];
 for(const [n,s]of seen){const r=byNum.get(n);req(r&&r.title===s.title,"Missing pinned version");if(s.updatedAt!==r.updatedAt)skew.push([n,s.updatedAt,r.updatedAt]);}
 const needed=[...new Set([...restOnly,...skew.map(r=>r[0])])].sort((a,b)=>a-b);
 eq(controls.map(c=>c.number).sort((a,b)=>a-b),needed,"Missing endpoint exception control");
 const moved=[];for(const c of controls){const r=byNum.get(c.number);if(c.headSha===r.headSha){req(c.baseSha===r.baseSha&&c.title===r.title,"Replaced comparison context");}else{req(c.updatedAt>hi&&nul(c.headSha)&&nul(c.baseSha),"Unexplained moved head");moved.push([c.number,r.headSha,c.headSha,c.updatedAt]);}}
 return {versions:order.length,search_unique:seen.size,complete_search_pages:search.length,rest_pages:pulls.length,rest_only:restOnly,time_discrepancies:skew,search_slice_exceptions:late,observed_rest_rank_inversions:ranks,endpoint_controls:needed.length,moved_after_capture:moved,source_clearance:false};
}
module.exports=replay;
if(require.main===module){const fs=require("node:fs"),path=require("node:path"),d=process.argv[2]||__dirname,read=x=>JSON.parse(fs.readFileSync(path.join(d,x)));console.log(JSON.stringify(replay(read("pulls.json"),read("search.json"),read("controls.json"),read("roster.json"))));}
