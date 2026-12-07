function prescribedProjection(S,L,small=105) {
 if(L.length>29)throw Error('prescribed solver supports up to 29 labels'); const n=L.length,bits=L.map((k,i)=>1<<i),full=2**n-1,W=L.flatMap(k=>[k,k+1]),H=L.flatMap(k=>[k+1,k]),groups=Array.from({length:small+1},()=>[]),path=[];
 function list(i,d,m,max){if(d)groups[d].push([m,max,path.slice()]);for(let j=i;j<n;j++){const k=L[j];if(d+k>small)break;for(const c of [2*j,2*j+1])if(d+H[c]<=small){path.push(c);list(j+1,d+H[c],m|bits[j],Math.max(max,W[c]));path.pop();}}}
 list(0,0,0,0);const seen=new Map();function domain(d,m,space){const key=m+':'+d+':'+Math.min(space,L[n-1]+1);let o=seen.get(key);if(o)return o;let mandatory=full;const choices=[];for(const a of groups[d])if(!(a[0]&m)&&a[1]<=space){choices.push(a);mandatory&=a[0];}o={choices,mandatory};if(seen.size>14000)seen.clear();seen.set(key,o);return o;}
 function run(segments,cap=1000,accept=null,hint=null) {const debt=new Int16Array(S+1),trace=[],need=new Int16Array(S);let prev=0;for(let i=0;i<segments.length;i++){const[x,d]=segments[i];debt[x]=d-prev;prev=d;if(i+1<segments.length)need.fill(d,x,segments[i+1][0]);}const r={status:'exhausted',nodes:0,answer:null,projections:0},memo=new Set();
  const area=L.reduce((a,k)=>a+k*(k+1),0);if(need.reduce((a,k)=>a+k,0)!==area)throw Error('residual area mismatch');
  function step(from,used){let x=from;while(x<S&&debt[x]===0)x++;if(x===S){if(debt[S]||used!==full)return false;r.projections++;const q=trace.map(([a,cs])=>[a,cs.slice()]).sort((a,b)=>a[0]-b[0]);if(accept&&!accept(q))return false;r.status='projection';r.answer=q;return true;}
   if(debt[x]<0)return false;if(r.nodes>=cap){r.status='limit';return true;}r.nodes++;
   const rest=full^used,i=31-Math.clz32(rest&-rest),min=rest?L[i]:S+1;for(let j=i;j<n&&j>=0;j++)if(rest&bits[j]&&x+L[j]>S)return false;
   let at=x,best=Infinity,chosen=null,mandatory=0;const until=Math.min(S,x+min);
   for(let p=x;p<until;p++){const d=debt[p];if(d<0)return false;if(!d||d>small)continue;const {choices,mandatory:local}=domain(d,used,S-p);if(!choices.length||(local&mandatory))return false;mandatory|=local;if(choices.length<best){best=choices.length;at=p;chosen=choices;}}
   const mark=used+'|'+Array.from(debt.subarray(x)).map((d,i)=>d?String.fromCharCode(i+x,d+S):'').join('');if(memo.has(mark))return false;const d=debt[at],originalCount=r.projections;debt[at]=0;
   function trySet(cs,next){if(hint&&!hint(at,cs))return false;for(const c of cs)debt[at+W[c]]+=H[c];trace.push([at,cs]);const yes=step(x,next);trace.pop();for(const c of cs)debt[at+W[c]]-=H[c];return yes;}
   let stop=false;if(chosen){for(const [m,len,cs]of chosen)if(trySet(cs,used|m)){stop=true;break;}}
   else{const suffix=Array(n+1);suffix[n]=1n;const keep=(1n<<BigInt(d+1))-1n;for(let i=n-1;i>=0;i--){const a=suffix[i+1];let b=a;if(!(used&bits[i]))for(const c of [2*i,2*i+1])if(at+W[c]<=S)b|=a<<BigInt(H[c]);suffix[i]=b&keep;}
    const added=[];function pick(i,left,m){if(!left)return trySet(added,m);if(i===n||!(suffix[i]>>BigInt(left)&1n))return false;if(!(m&bits[i]))for(const c of [2*i,2*i+1])if(at+W[c]<=S&&H[c]<=left){added.push(c);const s=pick(i+1,left-H[c],m|bits[i]);added.pop();if(s)return true;}return pick(i+1,left,m);}stop=pick(0,d,used);}
   debt[at]=d;if(!stop&&originalCount===r.projections){if(memo.size>2000)memo.clear();memo.add(mark);}return stop;
  }
  step(0,0);return r;
 }
 return {run};
}
function screenWithPrescribed(S,L,B,quads,tools,opts){const {axisProfiles,prescribed,expand,finish}=tools,cache=new Map();const result={quads:quads.length,closed:0,open:[],axisOrders:0,profiles:0,profileNodes:0,profileCaps:0,physical:0,physicalNodes:0,physicalCaps:0,solutions:[]};
 for(const {quad,ordinal} of quads){const used=new Set(quad.flatMap(i=>B[i].map(c=>c>>1))),rest=L.filter((_,i)=>!used.has(i)),key=rest.join(',');let obj=cache.get(key);if(!obj){obj={g:prescribed(S,rest,Math.min(105,S)),profiles:new Map()};if(cache.size>=4)cache.clear();cache.set(key,obj);}
   const a=[0,1].sort((i,j)=>{const cost=x=>B[quad[x*2]].length+B[quad[x*2+1]].length;return cost(i)-cost(j);}),passes=[[],[]];let dead=false;
   for(const axis of a){const rr=axisProfiles(S,L,B,quad,axis,100000,100000);if(rr.tested!==rr.total||rr.matched!==rr.kept.length)throw Error('incomplete ordering catalogue');result.axisOrders+=rr.tested;
    for(const row of rr.kept){const k=JSON.stringify(row[2]);let v=obj.profiles.get(k);if(v===undefined){const z=obj.g.run(row[2],opts.cap);v=z.status;result.profiles++;result.profileNodes+=z.nodes;result.profileCaps+=Number(v==='limit');if(obj.profiles.size>=4000)obj.profiles.clear();obj.profiles.set(k,v);}
     if(v!=='exhausted')passes[axis].push(row);}
    if(!passes[axis].length){dead=true;break;}}
   if(dead){result.closed++;continue;}
   const available=passes[0].length*passes[1].length;if(opts.geometry===0){result.open.push([ordinal,...passes.map(x=>x.length)]);continue;}
   let sampled=0,pending=false;outer:for(const v of passes[0])for(const h of passes[1]){if(sampled>=opts.geometry){pending=true;break outer;}sampled++;const pos=expand(S,L,[v[0],v[1],h[0],h[1]]);if(!pos)continue;const z=finish(S,pos.p,pos.r,opts.geometryCap);result.physical++;result.physicalNodes+=z.nodes;if(z.limit){result.physicalCaps++;pending=true;}if(z.answer){result.solutions.push({ordinal,quad,tiles:z.answer});return result;}}
   if(pending)result.open.push([ordinal,...passes.map(x=>x.length)]);else result.closed++;
 }
 return result;
}
function profileControls(boards,make){const answers=[];for(const t of boards){const S=Math.max(...t.map(v=>v[1]+v[3]));for(let mode=0;mode<4;mode++){const rest=t.filter((r,i)=>mode===0?r[1]&&r[2]&&r[1]+r[3]<S&&r[2]+r[4]<S:(i+mode)%4!==0).slice(0,12);if(!rest.length)continue;
const L=rest.map(a=>a[0]).sort((a,b)=>a-b),g=make(S,L,Math.min(S,50));for(const axis of [1,2]){const w=axis+2,h=axis===1?4:3,arr=new Int16Array(S),starts=new Map();for(const v of rest){for(let x=v[axis];x<v[axis]+v[w];x++)arr[x]+=v[h];if(!starts.has(v[axis]))starts.set(v[axis],[]);starts.get(v[axis]).push(2*L.indexOf(v[0])+(v[w]>v[0]));}const seg=[];for(let x=0;x<S;x++)if(x===0||arr[x]!==arr[x-1])seg.push([x,arr[x]]);seg.push([S,0]);const signature=a=>a.slice().sort((a,b)=>a-b).join(),z=g.run(seg,3000,null,(x,cs)=>signature(cs)===signature(starts.get(x)||[]));if(z.status!=="projection")throw Error(JSON.stringify({L,S,axis,seg,z}));answers.push([S,L.length,axis,z.nodes]);}}}return answers;}
function compareProfiles(known,alternative){let seed=1297461;const rand=k=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%k;},out={accepted:0,excluded:0,totalStates:0};for(let j=0;j<360;j++){const S=12+rand(14),n=3+rand(4),L=[];while(L.length<n){const k=1+rand(10);if(!L.includes(k))L.push(k);}L.sort((a,b)=>a-b);const a=Array(S).fill(0);for(const k of L){const w=k+rand(2),h=2*k+1-w,x=rand(S-w+1);for(let p=x;p<x+w;p++)a[p]+=h;}if(j%2){let m=rand(S);while(!a[m])m=(m+1)%S;const t=rand(S);a[m]--;a[t]++;}
 const profile=[];for(let p=0;p<S;p++)if(!p||a[p]!==a[p-1])profile.push([p,a[p]]);profile.push([S,0]);
 const u=known(S,L,profile,300000),v=alternative(S,L,Math.min(35,S)).run(profile,300000);if(u.status==='limit'||v.status==='limit'||u.status!==v.status)throw Error(JSON.stringify({S,L,profile,u,v}));if(v.status==='projection')out.accepted++;else out.excluded++;out.totalStates+=u.nodes+v.nodes;}return out;}
export {prescribedProjection,screenWithPrescribed,profileControls,compareProfiles};
