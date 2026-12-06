// Reconstruct the exact frozen 85-root primary input with caller-supplied immutable JSON and geometry.
// Archive prefixes case/, short/, and positive/ identify direction-33-native, short-domain, and positive-323.
// Ops supplies the original bare reconstruction, signed projection, native enumerator, SHA256, base64 and zlib decoding.
export function conditionalPrimary(k,read,ops){
 const {g,reverseNative,project,hash,inflate}=ops,{N,F}=g,primary=read('case/fixed-host-quotient.json').primary_tables[k===1660?0:1],rounds=read('case/primary-fixed-points.json').models.find(p=>p.template===k).rounds,ledger=read('case/primary-'+k+'-physical-delta.json');
 let state={K:g.K,flags:Uint8Array.from(g.K,(c,i)=>(Math.floor(i/N)===2?0:g.st[c]))};
 for(const w of rounds){state=reverseNative(g,{...state,hosts:[primary],extra:[]});if(state.failure||hash(state.flags)!==w.flags||hash(new Uint8Array(state.K.buffer))!==w.groups)throw Error('Earlier primary wave differs');}
 const flags=new Uint8Array(N*F);for(const i of[0,1150,2300,3450]){const r=read('short/bare-physical-flags-'+i+'.json');flags.set(inflate(r.flags_zlib_base64),i*N);}
 if(hash(flags)!==ledger.bare_shard_aggregate_sha256)throw Error('Earlier physical shards differ');
 for(const i of read('positive/nonvector-plane-1/conditional-39/native-host-check/marked-635162/bare-physical-class-4586-overlay.json').new_exterior_indices){if(flags[i]===1)throw Error('Contradictory bare flag');flags[i]=2;}
 let last=-1,n=0,m=1;for(const byte of ops.decode64(ledger.delta_base64)){n+=(byte&127)*m;if(byte&128){m*=128;continue;}last+=1+(n>>1);if(flags[last])throw Error('Repeated physical premise');flags[last]=1+(n&1);n=0;m=1;}
 if(hash(flags)!==ledger.flags_sha256)throw Error('Physical antecedent differs');
 state=project(g,{K:state.K,flags,hosts:[primary],extra:[]});
 if(state.failure||hash(state.flags)!==ledger.flags_sha256||hash(new Uint8Array(state.K.buffer))!==ledger.class_sha256)throw Error('Primary checksum mismatch');
 return {state,primary};
}

export function conditionalSigned(k,read,ops,state){
 const {g,hash,decode64}=ops,{N,F,rep,add,sub}=g,j=k===1660?0:1,A='case/aperiodic-optional/class-expansion/',old=read('case/all-native-conditional-mask.json'),b=decode64(old.packed_base64),prior=new Uint8Array(old.raw_bytes);let x=0,y=0;
 while(x<b.length){const m=b[x++],n=(m&127)+1;if(m&128)prior.fill(b[x++],y,y+n);else{prior.set(b.subarray(x,x+n),y);x+=n;}y+=n;}if(hash(prior)!==old.mask_sha256)throw Error('Base signed mask');
 const mark=(bits,d,t)=>{for(const a of[d,rep[add(d,t)],rep[sub(d,t)]]){const i=N*a+t;bits[i>>3]|=1<<(i&7);}},signed=new Uint8Array(prior.length),pos=[];
 for(let f=0;f<F;f++){const P=[],O=[];for(let i=0;i<N;i++){const flag=state.flags[f*N+i];if(flag===1)P.push(i);if(flag===2)O.push(i);}pos.push(P);
  for(let i=1;i<P.length;i++)for(let h=0;h<i;h++){const d=rep[sub(P[i],P[h])],s=add(P[i],P[h]);for(const z of O){const t=add(s,z),v=N*d+t;if(!(signed[v>>3]&(1<<(v&7))))mark(signed,d,t);}}}
 if(hash(signed)!==read('case/primary-'+k+'-physical-delta.json').signed_pair_exterior_sha256)throw Error('Pair exterior bitmap');
 for(let i=0;i<prior.length;i++)prior[i]|=signed[i];
 const reduced=read('case/after-reduced-signed-clauses-all-native.json'),opt=read('case/aperiodic-optional/optional-census.json'),np=read('case/aperiodic-optional/native-propagation/primary-'+k+'.json'),prev=read('case/aperiodic-optional/native-propagation/signed-domain.json'),last=read('case/ambient-pencils/native-domains/1660-030-third/complete-root.json'),cert=read(A+'primary-'+k+'-signed.json'),cl=read(A+'signed-projection.json');
 for(const[d,t]of[...read('case/after-80-native-contradictions.json').new_orbits,[1415,0],...reduced.additional_long_orbits_after_old80_and_new_short])mark(prior,d,t);
 for(const z of np.extra_exterior){const P=pos[2];for(let i=1;i<P.length;i++)for(let h=0;h<i;h++)mark(prior,rep[sub(P[i],P[h])],add(z,add(P[i],P[h])));}
 for(const[d,t]of[...opt.consequences.new_signed_families,...prev.fresh,...last.new_families_under_D33])mark(prior,d,t);
 if(hash(prior)!==cert.prior_signed_sha256)throw Error('Earlier signed input');for(const[d,t]of cert.direct_families)mark(prior,d,t);if(hash(prior)!==cert.sha256)throw Error('Signed expansion');
 for(const[d,t]of cl.new_signed_orbits)mark(prior,d,t);if(!j)mark(prior,112,1265);
 const orig=read('positive/template-bank/joint-independent/global-cap/native-36-original-survivor-bitmaps.json').supports,cat=read('case/fixed-host-quotient.json').catalogue,rem=cl.models[j],gone=Array.from({length:36},()=>new Set());for(const[s,id]of[...rem.earlier_removed,...rem.removed,...(j?[]:[[19,1301]])])gone[s].add(id);
 const bank=[];ops.rebuild(cat,orig.map((r,i)=>({...r,survivor_bitmap:prev.models[j].updated_domains[i][2]})),gone,r=>bank.push(r));if(bank.length!==(j?22372:21195))throw Error('Native signed model bank');
 return {bank,prior};
}
