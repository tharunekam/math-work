function fixedPerimeterPrefixes(S,L,B,records,E,graph){const engine=E.projectionEngine(S,S,L,S>=376?150:Math.min(S,43)),cs=L.flatMap((k,i)=>[2*i,2*i+1]),maps=B.map(b=>new Map(b.map(c=>[c>>1,c]))),bit=L.map((k,i)=>1n<<BigInt(i)),mask=B.map(b=>b.reduce((a,c)=>a|bit[c>>1],0n)),schedules=new Map();
const reserve=records.map((r,i)=>mask[i]|BigInt('0x'+(r.required||'0'))),paired=records.map(r=>(r.pairs||[]).map(p=>BigInt('0x'+p)));
function orders(j,left,right){const lo=B[j].filter(c=>mask[left]&bit[c>>1]),hi=B[j].filter(c=>mask[right]&bit[c>>1]);if(lo.length!==1||hi.length!==1||lo[0]===hi[0])throw Error('non-corner');const key=j+','+lo[0]+','+hi[0],prior=schedules.get(key);if(prior)return prior;const mid=B[j].filter(c=>c!==lo[0]&&c!==hi[0]),at=new Map(),coords=new Map();let count=0;
 function perm(pos){if(pos<mid.length){for(let k=pos;k<mid.length;k++){[mid[pos],mid[k]]=[mid[k],mid[pos]];perm(pos+1);[mid[pos],mid[k]]=[mid[k],mid[pos]];}return;}
 const flag=1n<<BigInt(count++);let x=0;for(const code of [lo[0],...mid,hi[0]]){const c=code^1,k=x*128+c;at.set(k,(at.get(k)||0n)|flag);coords.set(x,(coords.get(x)||0n)|flag);x+=L[c>>1]+(c%2);}if(x!==S)throw Error('bad extent');}
 perm(0);const result={id:j,at,coords,all:(1n<<BigInt(count))-1n};schedules.set(key,result);return result;}
function test(left,right,bot,top,horizon,cap,hint=null){const d=orders(bot,left,right),u=orders(top,left,right),excluded=reserve[right],bad=paired[right];
 const cross={begin:()=>[d.all,u.all],endMask(a,b){return(BigInt(b>>>0)<<32n)|BigInt(a>>>0);},next(current,ends,codes,x){let started=0n,probeD=-1,probeU=-1;for(const c of codes){const i=c>>1,b=bit[i];if(excluded&b)return null;started|=b;if(mask[bot]&b){if(probeD!==-1)return null;probeD=c;}if(mask[top]&b){if(probeU!==-1)return null;probeU=c;}}
  const y=ends&mask[bot],z=ends&mask[top];if((y&(y-1n))||(z&(z-1n))||Boolean(y)!==(probeD!==-1)||Boolean(z)!==(probeU!==-1))return null;
  const B0=current[0]&(probeD===-1?~(d.coords.get(x)||0n):(d.at.get(128*x+probeD)||0n));if(!B0)return null;
  const T0=current[1]&(probeU===-1?~(u.coords.get(x)||0n):(u.at.get(128*x+probeU)||0n));return T0?[B0,T0]:null;}};
 const result=engine.run(B[left],cap,{prefix:true,optional:true,horizon,cross,hint,canFinish(l,r){const used=(BigInt(r>>>0)<<32n)|BigInt(l>>>0);return !bad.some(q=>(q&used)===q);}});return result;}
function pass(quads,{horizon=137,cap=90}={}){const out={input:quads.length,cap,horizon,survivors:[],states:0,temporalRejects:0,directions:0,budget:0};for(const q of quads){let pass=true;for(const [l,r,b,t]of[q,[q[1],q[0],q[2],q[3]],[q[2],q[3],q[0],q[1]],[q[3],q[2],q[0],q[1]]]){const z=test(l,r,b,t,horizon,cap);out.states+=z.nodes;out.directions++;out.temporalRejects+=z.cross||0;if(z.status==='limit')out.budget++;if(z.status==='exhausted'){pass=false;break;}}if(pass)out.survivors.push(q);}return out;}
return{test,pass};}
function frameList(g,pairs){const z=[];for(const [l,r] of pairs){const a=g.partners(l,r);for(let i=0;i<a.length;i++){if(a[i]<=l)continue;for(let j=i+1;j<a.length;j++)if(g.oppositePair(a[i],a[j]))z.push([l,r,a[i],a[j]]);}}return z;}
export {fixedPerimeterPrefixes,frameList};
