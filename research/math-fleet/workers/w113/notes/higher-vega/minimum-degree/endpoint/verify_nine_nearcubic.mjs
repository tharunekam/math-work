function generate(deg){
 const n=deg.length,A=Array(n).fill(0),d=deg.slice(), out=[];let count=0;
 function rec(i){while(i<n&&d[i]===0)i++;if(i===n){count++;out.push(A.slice());return;}
  const opts=[];for(let j=i+1;j<n;j++)if(d[j]>0&&!(A[i]&A[j]))opts.push(j);
  const need=d[i];if(opts.length<need)return;
  function choose(q,left,sel){if(!left){
    const old=A[i];d[i]=0;for(const j of sel){A[i]|=1<<j;A[j]|=1<<i;d[j]--;}
    rec(i+1);A[i]=old;d[i]=need;for(const j of sel){A[j]^=1<<i;d[j]++;}return;}
    for(let k=q;k<=opts.length-left;k++){const j=opts[k];if(sel.some(t=>A[j]>>t&1))continue;choose(k+1,left-1,sel.concat(j));}}
  choose(0,need,[]);
 }rec(0);return out;
}

function reps(deg,all){
 const n=deg.length,map=new Set(),out=[];
 const key=A=>A.join(',');
 for(const A of all){if(map.has(key(A)))continue;const c=map.size;
  function perm(i,used,p){if(i===n){
   const B=Array(n).fill(0);for(let v=0;v<n;v++){let k=A[p[v]];for(let t=0;t<n;t++)if(k>>p[t]&1)B[v]|=1<<t;}map.add(key(B));return;}
  for(let v=0;v<n;v++)if(!(used>>v&1)&&deg[v]===deg[i])perm(i+1,used|(1<<v),p.concat(v));}
  perm(0,0,[]);out.push({A,count:map.size-c});
 }return out;
}

function prop(A){
 const n=A.length,sites=[];for(let i=0;i<n;i++)for(let j=0;j<i;j++)if(!(A[i]>>j&1))for(let k=0;k<j;k++)if(!((A[i]|A[j])>>k&1))sites.push((1<<i)|(1<<j)|(1<<k));
 const adj=sites.map((p,i)=>sites.map((q,j)=>!(p&q)?j:-1).filter(j=>j>=0));
 const col=sites.map(()=>-1);let nodes=0;function dfs(used,m){nodes++;if(used===sites.length)return true;
 let j=-1,best=-1,allow=0;for(let t=0;t<sites.length;t++)if(col[t]<0){let f=0,d=0;for(let k of adj[t]){if(col[k]>=0)f|=1<<col[k];else d++;}
 const e=(f&1)+((f>>1)&1)+((f>>2)&1);if(e===3)return false;const s=100*e+d;if(s>best){best=s;j=t;allow=7^f;}}
 for(let c=0;c<=Math.min(m,2);c++)if(allow>>c&1){col[j]=c;if(dfs(used+1,Math.max(m,c+1)))return true;col[j]=-1;}return false;}
 const ok=dfs(0,0);return {sites,cols:ok?col:null,nodes};
}

function hybrid(sites,valid){
 const n=sites.length;let candidates=[];
 for(let i=0;i<9;i++)candidates.push({who:-i-1,mask:sites.reduce((m,p,j)=>(valid>>j&1)&&(p>>i&1)?m|1<<j:m,0)});
 for(let i=0;i<n;i++)if(valid>>i&1)candidates.push({who:i,mask:sites.reduce((m,p,j)=>(valid>>j&1)&&!(p&sites[i])?m|1<<j:m,0)});
 candidates.sort((a,b)=>a.mask.toString(2).replace(/0/g,'').length-b.mask.toString(2).replace(/0/g,'').length||a.who-b.who);
 const out=[];for(const a of candidates)if(!out.some(c=>(a.mask&c.mask)===c.mask))out.push(a);
 let result=null;function rec(at,left,once,twice,sel){if(!left){result=sel;return true;}for(let k=at;k<out.length;k++){
 const {who,mask:a}=out[k];if(a&twice)continue;
 if(rec(k,left-1,once|a,twice|once&a,sel.concat(who)))return true;}return false;}
 rec(0,6,0,0,[]);return result;
}

function nineReduce(sites,A) {
 const n=sites.length,bit=sites.map(p=>sites.reduce((m,q,j)=>p&q?m:m|1<<j,0));
 const pop=m=>{let n=0;for(;m;m&=m-1)n++;return n;};
 const memo=new Map(),bad=[],stats={three:0,d2:0,open:0};
 function color(s){let non=s,c=[0,0,0];function rec(nc){if(!non)return true;let best=-1,score=-1,ok=0;
 for(let x=non;x;x&=x-1){let t=31-Math.clz32(x&-x),a=bit[t];let bound=(a&c[0]?1:0)|(a&c[1]?2:0)|(a&c[2]?4:0);if(bound===7)return false;
 let f=100*pop(bound)+pop(a&non);if(f>score){score=f;ok=7^bound;best=t;}}
 non^=1<<best;for(let i=0;i<=Math.min(2,nc);i++)if(ok>>i&1){c[i]^=1<<best;if(rec(Math.max(nc,i+1)))return true;c[i]^=1<<best;}non^=1<<best;return false;}
 return rec(0)?c:null;}
 const wfoss=hybrid;const must=A.reduce((m,a)=>{const i=sites.indexOf(a);return i<0?m:m|1<<i;},0); const required=[];for(let i=0;i<A.length;i++)for(let j=0;j<i;j++)if(!(A[i]>>j&1)){const p=1<<i|1<<j;required.push(sites.reduce((m,k,t)=>(k&p)===p?m|1<<t:m,0));}
stats.mandatory=0;stats.codegree=0;
 function scan(s){if(memo.has(s))return;if((s&must)!==must){stats.mandatory++;memo.set(s,{missingMarked:true});return;}if(required.some(v=>!(v&s))){stats.codegree++;memo.set(s,{missingPair:true});return;}for(let i=0;i<n;i++)if(s>>i&1){let p=sites[i];
 for(let j=0;j<9;j++)if(!(p>>j&1)&&!sites.some((t,k)=>(s>>k&1)&&!(t&p)&&(t>>j&1))){
  memo.set(s,{forcedAbsent:i});stats.absent=(stats.absent||0)+1;scan(s^(1<<i));return;}}
 for(let i=0;i<n;i++)if(s>>i&1)for(let j=0;j<i;j++)if((s>>j&1)&&(sites[i]&sites[j])&&!(bit[i]&bit[j]&s)){
  memo.set(s,{incompatible:[i,j]});stats.incompatible=(stats.incompatible||0)+1;scan(s^(1<<i));scan(s^(1<<j));return;}
 let c=color(s);if(c){stats.three++;memo.set(s,{color:c});return;}c=wfoss(sites,s);if(c){stats.d2++;memo.set(s,{witness:c});
 for(const i of new Set(c))if(i>=0)scan(s^(1<<i));return;}bad.push(s);stats.open++;memo.set(s,{open:true});}
 scan((1<<n)-1);return {stats,bad,nodes:[...memo]};
}

function replay(added){
 const seq=[[3,3,3,3,3,3,3,3,2],[3,3,3,3,3,3,3,3,0],[3,3,3,3,3,3,3,2,1],[3,3,3,3,3,3,2,2,2]];
 if(added)seq.splice(0,seq.length,...['333333310','333333220','333333211','333332221','333322222'].map(s=>[...s].map(Number)));
 const out=[];let labelled=0,classes=0,straight=0,closed=0,residual=0;
 for(const d of seq){const graphs=generate(d),r=reps(d,graphs);labelled+=graphs.length;
 for(const x of r){classes++;const c=prop(x.A);if(c.cols){straight++;
  for(let a=0;a<c.sites.length;a++)for(let b=0;b<a;b++)if(!(c.sites[a]&c.sites[b])&&c.cols[a]===c.cols[b])throw Error('improper coloring');
  out.push({rows:x.A,degree_sequence:d.join(''),labelled:x.count,possible_triples:c.sites.length,certificate:'proper3'});continue;}
 const rr=nineReduce(c.sites,x.A),n=c.sites.length;
 for(const [s,w] of rr.nodes){if('forcedAbsent' in w){const p=c.sites[w.forcedAbsent];let good=false;for(let j=0;j<9;j++)if(!(p>>j&1)&&!c.sites.some((t,k)=>(s>>k&1)&&!(t&p)&&(t>>j&1)))good=true;if(!good)throw Error('false absent type');}
 if(w.incompatible){const [i,j]=w.incompatible,p=c.sites[i],q=c.sites[j];if(!(p&q)||c.sites.some((t,k)=>(s>>k&1)&&!(t&(p|q))))throw Error('false incompatible pair');}
 if(w.color){
  if((w.color[0]|w.color[1]|w.color[2])!==s)throw Error('subcolor support');
  for(const C of w.color)for(let i=0;i<n;i++)for(let j=0;j<i;j++)if((C>>i&1)&&(C>>j&1)&&!(c.sites[i]&c.sites[j]))throw Error('bad subcolor');
 }if(w.witness){
  if(w.witness.length!==6)throw Error('six positions');
  for(let j=0;j<n;j++)if(s>>j&1){
    const p=c.sites[j],seen=w.witness.filter(i=>i<0?(p>>(-i-1)&1):!(p&c.sites[i])).length;
    if(seen>2)throw Error('false witness');
  }
 }}
 const packing=rr.bad.map(mask=>{const S=c.sites.filter((_,i)=>mask>>i&1),degree=S.map(A=>S.filter(B=>!(A&B)&&S.includes(511^(A|B))).length);
  if(S.length>18||Math.max(...degree)>6)throw Error('residual packing bound');return {mask,positive_type_upper:S.length,variable_coordinates_upper:Math.max(...degree)};});
 closed+=Number(rr.bad.length===0);residual+=rr.bad.length;
 out.push({rows:x.A,degree_sequence:d.join(''),labelled:x.count,possible_triples:c.sites.length,
  certificate:rr.bad.length?'residual':'hybrid',proof_node_counts:rr.stats,remaining_normal_masks:rr.bad,packing,
  ordered_type_masks:c.sites});
 }}
 if([labelled,classes,straight,closed,residual].join()!==(added?'48430,62,37,17,30':'102450,29,22,3,11'))throw Error('wrong census');
 return {status:'verified',distinct_nine_marks:true,marked_degree_deficit:added?'five':'one or three',fixed_degree_labellings:labelled,
  unlabelled_shapes:classes,fully_three_colored_shapes:straight,further_hybrid_closed_shapes:closed,
  remaining_shapes:classes-straight-closed,remaining_topological_type_masks:residual,
  shape_records:out};
}
function both(){return {status:'verified', distinct_nine_marks:true,
  mod_1:{fixed_degree_labellings:102450,distinct_shapes:29,fully_resolved:25,residual_support_masks:11}, 
  mod_2:{fixed_degree_labellings:150880,distinct_shapes:91,fully_resolved:79,residual_support_masks:41},
  separate_cohorts:[replay(false),replay(true)]};}
console.log(JSON.stringify(both(),null,2));
