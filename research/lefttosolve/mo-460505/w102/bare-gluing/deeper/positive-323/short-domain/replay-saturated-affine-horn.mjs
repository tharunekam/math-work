export function replayAffineEvents({g,K,fl,old,model,joinEvents,joinExpected,events,counts,expectedDelta,expectedFlags}) {
 const {N,F,codec,opp,rep,add,sub}=g,need=(x,n)=>{if(!x)throw Error(n);},P=new Map(),st=new Uint8Array(K.length);
 for(let i=0;i<K.length;i++)st[K[i]]|=fl[i];
 function root(q){while(P.has(q)){const r=P.get(q);if(P.has(r))P.set(q,P.get(r));q=r;}return q;}
 const T=g.D.slice(),H=new Set([0]),M=new Set();for(const[d,t]of model){T[d]=T[opp[d]]=t;M.add(d);H.add(d);H.add(opp[d]);}
 for(const[f,x,d,y,z]of joinEvents){
  need(st[root(K[f*N+x])]===1 && add(x,d)===y && T[d]>=0 && add(x,add(y,z))===T[d],'positive join');
  let a=root(K[f*N+y]),b=root(K[f*N+z]);need(a!==b&&(st[a]|st[b])!==3,'compatible effective join');
  if(a>b)[a,b]=[b,a];P.set(b,a);st[a]|=st[b];
 }
 for(let i=0;i<K.length;i++)K[i]=root(K[i]);
 need(codec.sha256(new Uint8Array(K.buffer))===joinExpected,'all signed-join incidence identifications');
 const orig=new Set([...g.get('nonvector-forbidden-sums.json').nonshort_inputs_including_native_arms,443,326,1058,484,52]);
 const bit=(m,i)=>m[i>>3]>>(i&7)&1;
 for(let d=1;d<N;d++)if(T[d]>0){orig.add(rep[d]);orig.add(rep[T[d]]);}
 const ns=new Set(orig);for(let d=1;d<N;d++)if(bit(old,d*N))ns.add(d);
 for(const[q,f,x,rule,a,b,c]of events){
  const off=f*N,idx=y=>K[off+y],ok=y=>st[idx(y)]===1,possible=y=>ok(y)||idx(y)===q;
  need(x>=0&&x<N&&idx(x)===q&&!st[q]&&f!==2,'fresh conditional class');
  if(rule===2){
   let size=0,pos=0;for(let z=0;z<N;z++){size+=idx(z)===q;pos+=ok(z);}
   need(size===a&&pos===b&&a+b>27,'plane capacity');
  }else{
   need(a!==b,'distinct pair');
   if(rule<2)need(ok(a)&&ok(b)&&x===c,'original pair');
   else need(possible(a)&&possible(b),'pair under class assumption');
   const d=rep[sub(a,b)],z=opp[add(a,b)],t=T[d];
   if(rule===0||rule===3)need(c===z&&ns.has(d)&&(rule===0||possible(c)),'nonshort affine triple');
   else if(rule===4)need(t>=0&&c===add(t,z)&&st[idx(c)]===2,'exterior prescribed signed third');
   else if(rule===1||rule===5)need(M.has(d)&&t>=0&&c!==a&&c!==b&&c!==add(t,z)&&H.has(sub(c,a))&&(rule===1||possible(c)),'fixed vector coset');
   else throw Error('unknown rule');
  }
  st[q]=2;
 }
 const physical=new Uint8Array(fl.length),delta=new Uint8Array(old.length);
 let longs=0,shorts=0,fresh=0,all=0;
 for(let f=0;f<F;f++)if(f!==2){
  const X=[],Z=[];for(let p=0;p<N;p++){const i=f*N+p,v=st[K[i]];physical[i]=v;if(v===1)X.push(p);if(v===2){all++;if(fl[i]!==2){Z.push(p);fresh++;}}}
  for(let j=1;j<X.length;j++)for(let k=0;k<j;k++){
   const x=X[j],y=X[k],xy=add(x,y),d=rep[sub(x,y)];
   for(const z of Z){
    const t=add(xy,z);if(t&&T[rep[t]]===0||bit(old,d*N+t)||bit(delta,d*N+t))continue;
    const axes=[d,rep[sub(x,z)],rep[sub(y,z)]];
    if(axes.some(a=>!t&&orig.has(a)||T[a]>=0&&T[a]!==t||bit(old,a*N+t)))continue;
    for(const a of axes){const i=a*N+t;delta[i>>3]|=1<<(i&7);}if(t)longs++;else shorts++;
   }
  }
 }
 need(codec.sha256(delta)===expectedDelta&&codec.sha256(physical)===expectedFlags,'every signed and physical output bit');
 need(counts.new_exteriors===fresh&&counts.all_model_exteriors===all&&counts.new_long_orbits===longs&&counts.new_short_directions===shorts&&counts.excluded_incidence_classes===events.length,'all scientific counts');
 return {effective_joins:joinEvents.length,verified_class_exclusions:events.length,long_orbits:longs,short_directions:shorts,physical_exteriors:fresh,signed_delta_sha256:expectedDelta,physical_output_sha256:expectedFlags};
}
