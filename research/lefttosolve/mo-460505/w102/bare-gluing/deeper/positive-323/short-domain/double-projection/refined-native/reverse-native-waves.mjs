// Independent pencil-order and fragment-owner reconstruction for W102 specimen 323.
// Scan the known line sums in reverse canonical order. For each marked fragment,
// count incidences with each translate of the current three-point line directly.
export function reverseProject(g,{K,flags,positive,hosts,extra,classFlags=false,only=null}) {
 const {N,F,add,sub,opp,rep}=g,V=F*N,T=g.D.slice(),H=[];for(const h of hosts){const cells=new Set([0]);for(const[a,t]of h){if(T[a]>=0&&T[a]!==t)throw Error('signed host conflict');T[a]=T[opp[a]]=t;cells.add(a);cells.add(opp[a]);}H.push(cells);}
 for(const[a,t]of extra){if(T[a]>=0&&T[a]!==t)throw Error('extra signed conflict');T[a]=T[opp[a]]=t;}
 const p=new Uint32Array(V);for(let i=0;i<V;i++)p[i]=i;function root(i){while(i!==p[i]){p[i]=p[p[i]];i=p[i];}return i;}
 function join(i,j){let a=root(K[i]),b=root(K[j]);if(a!==b){if(a<b)p[b]=a;else p[a]=b;}}
 const X=positive??Array.from({length:F},(_,f)=>{const pts=[];if(f!==2)for(let x=0;x<N;x++)if(flags[f*N+x]===1)pts.push(x);return pts;});
 const observed=new Set();for(let d=N-1;d>0;d--){if(rep[d]!==d||T[d]<0)continue;const t=T[d],least=t?Math.min(d,rep[add(d,t)],rep[sub(d,t)]):d,id=least*N+t;if(d!==least||only&&!only.has(least))continue;if(observed.has(id))continue;observed.add(id);
 const L=[0,d,sub(t,d)],on=new Set(L),u=Uint16Array.from({length:N},(_,x)=>x);function rt(i){while(i!==u[i]){u[i]=u[u[i]];i=u[i];}return i;}function link(i,j){let a=rt(i),b=rt(j);if(a===b)return false;u[b]=a;return true;}
 for(const l of L)for(let x=0;x<N;x++)if(!on.has(x)&&T[sub(l,x)]>=0){const z=sub(T[sub(l,x)],add(l,x));if(on.has(z))throw Error('degenerate');link(x,z);}
 const owners=[];
 for(let f=0;f<F;f++){if(f===2)continue;const points=X[f], hits=new Map();
 for(const x of points)for(const y of L){const w=sub(y,x);hits.set(w,(hits.get(w)||0)+1);}
 for(const [w,count] of hits){if(count<2)continue;let anchor=-1;for(const x of points){const z=add(x,w);if(on.has(z))continue;if(anchor<0)anchor=z;else link(z,anchor);}if(anchor<0)throw Error('rank not sufficient outside line');owners.push([f,w,anchor]);}} for(const h of H)if(h.has(d)){const outside=[...h].filter(x=>!on.has(x));for(const z of outside)link(z,outside[0]);}
 let blocks;for(;;){const groups=new Map();for(let a=0;a<N;a++)if(!on.has(a)){let r=rt(a);if(!groups.has(r))groups.set(r,[]);groups.get(r).push(a);}blocks=[...groups.values()].filter(q=>q.length>1);let changed=false;
 for(const q of blocks){if(q.length>24)return{failure:'capacity',pencil:[d,t],length:q.length};for(let i=1;i<q.length;i++)for(let j=0;j<i;j++){const x=q[i],y=q[j],s=T[sub(x,y)];if(s>=0){const z=sub(s,add(x,y));if(!on.has(z)&&link(x,z))changed=true;}}}if(!changed)break;}
 for(const [f,w,y]of owners){const k=f*N;for(const q of blocks){const a=k+sub(q[0],w);for(let j=1;j<q.length;j++)join(a,k+sub(q[j],w));}}
 const same=new Map();for(const o of owners){const c=rt(o[2]);if(!same.has(c))same.set(c,o);else{const [f,w]=same.get(c),[h,v]=o;for(let z=0;z<N;z++)join(N*f+sub(z,w),N*h+sub(z,v));}}
 for(let i=1;i<owners.length;i++)for(let j=0;j<i;j++){const[f,w,x]=owners[i],[h,v,y]=owners[j];if(rt(x)!==rt(y))join(N*f+sub(y,w),N*h+sub(x,v));}
 }
 const states=new Uint8Array(V);if(classFlags){for(let i=0;i<V;i++)if(flags[i])states[root(i)]|=flags[i];}else{for(let i=0;i<V;i++)if(flags[i])states[root(K[i])]|=flags[i];}
 const bad=states.indexOf(3);if(bad!==-1)return{failure:'status',class:bad};const phys=new Uint8Array(V),labels=new Uint32Array(V);for(let i=0;i<V;i++){const c=root(K[i]);labels[i]=c;if((i/N|0)!==2)phys[i]=states[c];}return {K:labels,flags:phys,pencils:observed.size};}
