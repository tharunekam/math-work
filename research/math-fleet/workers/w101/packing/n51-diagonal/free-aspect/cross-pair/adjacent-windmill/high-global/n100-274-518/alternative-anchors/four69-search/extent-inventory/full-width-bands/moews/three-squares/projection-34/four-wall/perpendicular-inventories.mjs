function crossWalls(labels,bank,records=null) {
 const n=bank.length,Z=Math.ceil(n/32),member=labels.map(()=>new Uint32Array(Z)),wide=labels.map(()=>new Uint32Array(Z)),opposite=bank.map(()=>new Uint32Array(Z)),key=new Map(),states=[];
 const split=s=>{const x=BigInt("0x"+s);return [Number(x&4294967295n)|0,Number(x>>32n)|0];};
 for(let j=0;j<n;j++){const set=bank[j],f=1<<(j%32),pos=j>>5;let l=0,h=0,a=0,b=0;for(const c of set){const i=c>>1,z=1<<(i%32);member[i][pos]|=f;if(c%2)wide[i][pos]|=f;if(i<32){l|=z;if(c%2)a|=z;}else{h|=z;if(c%2)b|=z;}}
  const extra=records?.[j],v=extra?split(extra.required||'0'):[0,0];states.push({l,h,a,b,L:l|v[0],H:h|v[1],pairs:(extra?.pairs??[]).map(split)});key.set(set.slice().sort((a,b)=>a-b).join(','),j);}
 for(let i=0;i<n;i++)for(let j=0;j<i;j++){const a=states[i],b=states[j];if((a.L&b.L)||(a.H&b.H)||a.pairs.some(([l,h])=>!(l&~b.L)&&!(h&~b.H))||b.pairs.some(([l,h])=>!(l&~a.L)&&!(h&~a.H)))continue;
  opposite[i][j>>5]|=1<<(j%32);opposite[j][i>>5]|=1<<(i%32);}
 const max=bank[0].reduce((sum,code)=>sum+labels[code>>1]+1-(code%2),0);
 const allowed=labels.map(()=>new Map());
 for(let j=0;j<n;j++){const initial=bank[j];for(const code of initial){const i=code>>1,dp=new Uint8Array(max+1);dp[0]=1;let top=0;
   for(const other of initial){if(other===code)continue;const w=labels[other>>1]+1-(other%2);for(let s=top;s>=0;s--)if(dp[s])dp[s+w]=1;top+=w;}
   for(let x=0;x<=top;x++)if(dp[x]){let v=allowed[i].get(x);if(!v){v=new Uint32Array(Z);allowed[i].set(x,v);}v[j>>5]|=1<<(j%32);}
 }}
 const single=(l,h)=>(l===0&&h!==0&&!(h&(h-1)))||(h===0&&l!==0&&!(l&(l-1)));
 function pair(v,prior){if(prior&&((v[prior[0]>>5]>>>(prior[0]%32))&1)&&((v[prior[1]>>5]>>>(prior[1]%32))&1))return prior;
  for(let z=0;z<Z;z++){let active=v[z];while(active){const bit=active&-active;active^=bit;const i=(z<<5)+31-Math.clz32(bit);
   for(let a=0;a<Z;a++){const partners=v[a]&opposite[i][a];if(partners)return[i,(a<<5)+31-Math.clz32(partners&-partners)];}}}return null;}
 function begin(root){const j=key.get(root.slice().sort((a,b)=>a-b).join(','));if(j===undefined)throw Error("root not in complete perpendicular bank");const x=states[j],valid=new Uint32Array(Z);
  for(let i=0;i<n;i++){const y=states[i],l=x.l&y.l,h=x.h&y.h;if(single(l,h)&&(((x.a^y.a)&l)||((x.b^y.b)&h)))valid[i>>5]|=1<<(i%32);}
  const p=pair(valid,null);return p?{v:valid,p}:null;}
 const cacheEnd=new Map(),cacheStart=new Map();
 function endMask(l,h){const k=(h>>>0)*4294967296+(l>>>0);if(cacheEnd.has(k))return cacheEnd.get(k);
  const any=new Uint32Array(Z),multiple=new Uint32Array(Z);for(let i=0;i<labels.length;i++)if((i<32?l:h)&(1<<(i%32)))for(let j=0;j<Z;j++){multiple[j]|=any[j]&member[i][j];any[j]|=member[i][j];}
  const out={any,multiple};if(cacheEnd.size>9000)cacheEnd.clear();cacheEnd.set(k,out);return out;}
 function newMask(cs,x){const k=x+':'+cs.join(',');if(cacheStart.has(k))return cacheStart.get(k);const any=new Uint32Array(Z),bad=new Uint32Array(Z);
  for(const c of cs){const i=c>>1,at=allowed[i].get(x);for(let j=0;j<Z;j++){const present=member[i][j];bad[j]|=(present&~(at?.[j]??0))|(any[j]&present)|(c%2?wide[i][j]:present&~wide[i][j]);any[j]|=present;}}
  const out={any,bad};if(cacheStart.size>9000)cacheStart.clear();cacheStart.set(k,out);return out;}
 function next(state,ends,cs,x){const starts=newMask(cs,x),v=new Uint32Array(Z);let nonempty=0;for(let j=0;j<Z;j++){v[j]=state.v[j]&~((ends.any[j]^starts.any[j])|ends.multiple[j]|starts.bad[j]);nonempty|=v[j];}if(!nonempty)return null;
  const p=pair(v,state.p);return p?{v,p}:null;}
 return{begin,endMask,next};
}
function crossPass(L,bank,indices,records,engine,makeBank,range,cap) {const cross=makeBank(L,bank,records),e=engine.projectionEngine(376,376,L,150),out={range,cap,states:0,perpendicularEliminations:0,limited:[],projections:[],coordinates:[]};for(const i of indices.slice(...range)){const a=e.run(bank[i],cap,{cross,accept(trace){const r=engine.realizeProjection(376,L,trace,2000000);out.projections.push({i,trace,realization:r});if(r.answer)out.coordinates.push({i,tiles:r.answer});return r.limited||!!r.answer;}});out.states+=a.nodes;out.perpendicularEliminations+=a.cross||0;if(a.status==="limit")out.limited.push(i);if(out.coordinates.length)break;}return out;}
function checkCross(boards,E,C){const results=[];for(const tab of boards){const S=Math.max(...tab.map(t=>t[1]+t[3])),L=tab.map(t=>t[0]).sort((a,b)=>a-b),edges=[0,1,2,3].map(d=>tab.filter(t=>[t[1]===0,t[1]+t[3]===S,t[2]===0,t[2]+t[4]===S][d]).map(([k,x,y,w,h])=>2*L.indexOf(k)+Number((d<2?w:h)>k))),g=E.projectionEngine(S,S,L,Math.min(43,S)),ctl=C(L,edges),fs=cs=>cs.slice().sort((a,b)=>a-b).join(',');for(const ax of [0,1]){const ref=new Map();for(const [k,x,y,w,h]of tab){const o=ax?y:x;if(!ref.has(o))ref.set(o,[]);ref.get(o).push(2*L.indexOf(k)+Number((ax?h:w)>k));}const res=g.run(edges[ax*2],2000,{cross:ctl,hint:(x,cs)=>fs(ref.get(x)??[])===fs(cs)});results.push([S,L.length,ax,res.status,res.nodes,res.projections]);if(!res.answer)throw Error('physical projection lost '+JSON.stringify(results));}if(S===16){for(const root of edges){const res=g.run(root,10000,{cross:ctl,accept(t){return!!E.realizeProjection(S,L,t).answer;}});if(res.status!=='projection')throw Error('unhinted physical 16-square lost');results.push([S,L.length,'unhinted',res.status,res.nodes,res.projections]);}}}return results;}
export {crossWalls, crossPass, checkCross};
