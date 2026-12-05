import {readFileSync,writeFileSync} from 'node:fs';
import {join} from 'node:path';
import {createHash} from 'node:crypto';
const sha=b=>createHash('sha256').update(b).digest('hex');
function geometry(input) {
  const N=2187,F=3481,field=new Uint16Array(N*N),opp=new Uint16Array(N),rep=new Uint16Array(N);
  for(let x=0;x<N;x++)for(let y=0;y<N;y++)field[N*x+y]=(x+y)%3+3*field[N*(x/3|0)+(y/3|0)];
  const add=(x,y)=>field[N*x+y];for(let x=0;x<N;x++){opp[x]=add(x,x);rep[x]=Math.min(x,opp[x]);}
  const D=Int16Array.from({length:N},(_,x)=>input.readInt16LE(2*x));
  return {N,F,add,sub:(x,y)=>add(x,opp[y]),rep,opp,D};
}

function project(g,{K,flags,positive,hosts,extra,classFlags=false,only=null}) {
 const {N,F,add,sub,opp,rep}=g,V=F*N,T=g.D.slice(),H=[];for(const h of hosts){const cells=new Set([0]);for(const[a,t]of h){if(T[a]>=0&&T[a]!==t)throw Error('signed host conflict');T[a]=T[opp[a]]=t;cells.add(a);cells.add(opp[a]);}H.push(cells);}
 for(const[a,t]of extra){if(T[a]>=0&&T[a]!==t)throw Error('extra signed conflict');T[a]=T[opp[a]]=t;}
 const p=new Uint32Array(V);for(let i=0;i<V;i++)p[i]=i;function root(i){while(i!==p[i]){p[i]=p[p[i]];i=p[i];}return i;}
 function join(i,j){let a=root(K[i]),b=root(K[j]);if(a!==b){if(a<b)p[b]=a;else p[a]=b;}}
 const X=positive??Array.from({length:F},(_,f)=>{const pts=[];if(f!==2)for(let x=0;x<N;x++)if(flags[f*N+x]===1)pts.push(x);return pts;}),pairs=Array.from({length:N},()=>[]);
 for(let f=0;f<F;f++)if(f!==2)for(const x of X[f])for(const y of X[f])if(x!==y)pairs[sub(y,x)].push(N*f+x);
 const observed=new Set();for(let d=1;d<N;d++){if(rep[d]!==d||T[d]<0)continue;const t=T[d],least=t?Math.min(d,rep[add(d,t)],rep[sub(d,t)]):d,id=least*N+t;if(only&&!only.has(least))continue;if(observed.has(id))continue;observed.add(id);
 const L=[0,d,sub(t,d)],on=new Set(L),u=Uint16Array.from({length:N},(_,x)=>x);function rt(i){while(i!==u[i]){u[i]=u[u[i]];i=u[i];}return i;}function link(i,j){let a=rt(i),b=rt(j);if(a===b)return false;u[b]=a;return true;}
 for(const l of L)for(let x=0;x<N;x++)if(!on.has(x)&&T[sub(l,x)]>=0){const z=sub(T[sub(l,x)],add(l,x));if(on.has(z))throw Error('degenerate');link(x,z);}
 const owners=[],seen=new Set();for(let i=1;i<3;i++)for(let j=0;j<i;j++)for(const c of pairs[sub(L[i],L[j])]){const f=Math.floor(c/N),w=sub(L[j],c%N),k=N*f+w;if(seen.has(k))continue;seen.add(k);const outside=X[f].map(x=>add(x,w)).filter(x=>!on.has(x));for(const z of outside)link(z,outside[0]);owners.push([f,w,outside[0]]);}
 for(const h of H)if(h.has(d)){const outside=[...h].filter(x=>!on.has(x));for(const z of outside)link(z,outside[0]);}
 let blocks;for(;;){const groups=new Map();for(let a=0;a<N;a++)if(!on.has(a)){let r=rt(a);if(!groups.has(r))groups.set(r,[]);groups.get(r).push(a);}blocks=[...groups.values()].filter(q=>q.length>1);let changed=false;
 for(const q of blocks){if(q.length>24)return{failure:'capacity',pencil:[d,t],length:q.length};for(let i=1;i<q.length;i++)for(let j=0;j<i;j++){const x=q[i],y=q[j],s=T[sub(x,y)];if(s>=0){const z=sub(s,add(x,y));if(!on.has(z)&&link(x,z))changed=true;}}}if(!changed)break;}
 for(const [f,w,y]of owners){const k=f*N;for(const q of blocks){const a=k+sub(q[0],w);for(let j=1;j<q.length;j++)join(a,k+sub(q[j],w));}}
 const same=new Map();for(const o of owners){const c=rt(o[2]);if(!same.has(c))same.set(c,o);else{const [f,w]=same.get(c),[h,v]=o;for(let z=0;z<N;z++)join(N*f+sub(z,w),N*h+sub(z,v));}}
 for(let i=1;i<owners.length;i++)for(let j=0;j<i;j++){const[f,w,x]=owners[i],[h,v,y]=owners[j];if(rt(x)!==rt(y))join(N*f+sub(y,w),N*h+sub(x,v));}
 }
 const states=new Uint8Array(V);if(classFlags){for(let i=0;i<V;i++)if(flags[i])states[root(i)]|=flags[i];}else{for(let i=0;i<V;i++)if(flags[i])states[root(K[i])]|=flags[i];}
 const bad=states.indexOf(3);if(bad!==-1)return{failure:'status',class:bad};const phys=new Uint8Array(V),labels=new Uint32Array(V);for(let i=0;i<V;i++){const c=root(K[i]);labels[i]=c;if((i/N|0)!==2)phys[i]=states[c];}return {K:labels,flags:phys,pencils:observed.size};}
const [geom,prepared,kString,recordPath,flagPath,groupsPath]=process.argv.slice(2),k=Number(kString);
if(!flagPath||![1857,1861].includes(k))throw Error('Usage: node saturate-primary-native.mjs GEOMETRY45 PREPARED PRIMARY_TEMPLATE RECEIPT FLAGS_OUT');
const input=readFileSync(geom),groupFile=readFileSync(join(prepared,'classes-'+k+'.bin')),flags=readFileSync(join(prepared,'flags-'+k+'.bin'));
const expectedGroups={1857:'04e4d157454b681a33b3f459e0d7e6a76da3b72e008f75b0f9b9257a86fc7075',1861:'644c029b43900b3a9696866f2eb6fee0221c4fc3f1fc4deef1ec1bc083abef9f'};
const expectedFlags={1857:'3c7f88b31be9584e871336e36e1127bdea042e7dfa35ea1968d0ba1fa31cff30',1861:'12bf06ccbd2db814dd29575c1b8660ad047d79454fb694ecf09b554985cbf5d7'};
if(sha(input)!=='027f47481fc32adb7073733ff0e740df1432c302a331fbac08e132672e04a323'||sha(groupFile)!==expectedGroups[k]||sha(flags)!==expectedFlags[k])throw Error('wrong fixed primary prerequisites');
if(new Uint8Array(Uint32Array.of(1).buffer)[0]!==1)throw Error('little-endian input required');
const g=geometry(input),h=readFileSync(join(prepared,'first-'+k+'.tsv'),'utf8').trim().split(/\r?\n/).map(l=>l.trim().split(/\s+/).map(Number));
const extra=[[1322,0],[271,850],[1121,850],[1308,850]],history=JSON.parse(readFileSync(recordPath)).models[String(k)];
let state={K:new Uint32Array(groupFile.buffer,groupFile.byteOffset,g.N*g.F),flags},last=[sha(groupFile),sha(flags)];
for(const [i,expected]of history.entries()){
 state=project(g,{K:state.K,flags:state.flags,hosts:[h],extra});
 if(state.failure)throw Error('projected conflict '+JSON.stringify(state.failure));
 const current=[sha(new Uint8Array(state.K.buffer)),sha(state.flags)];
 let pos=0,neg=0;for(const s of state.flags){if(s===1)pos++;if(s===2)neg++;}
 if(current[0]!==expected.groups||current[1]!==expected.physical||pos!==expected.pos||neg!==expected.neg||state.pencils!==expected.pencils)throw Error('different projected primary partition');
 const stable=current.every((x,j)=>x===last[j]);if(stable!==(i===history.length-1))throw Error('incorrect fixed point');
 last=current;
}
writeFileSync(flagPath,state.flags);if(groupsPath)writeFileSync(groupsPath,new Uint8Array(state.K.buffer));console.log(JSON.stringify({primary:k,fixedPoint:last,rounds:history.length}));
