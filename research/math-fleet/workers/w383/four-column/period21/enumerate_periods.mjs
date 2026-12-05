function exactLive(P,limit){
 const rep=n=>{let w=0;for(let j=0;j<P;j+=7)w+=n*2**j;return w;};const M=2**P-1,lead=2**(P-1);let A=[rep(61)],B=[rep(85)],raw=[1],live=[1];
 for(let d=1;d<501;d++){
 let total=0,C=[],D=[];
 for(let j=0;j<A.length;j++){
  const a=A[j],b=B[j],q=(a^((b>>>1)+(b&1)*lead))&M;if((b&~q)!==0)throw Error('not live');
  let ones=0,v=b;while(v){v&=v-1;ones++;}total+=2**ones;
  const known=q&~b;
  function rec(t,m,prev,first){
   if(t===P){if(prev===0||first===(1-((b>>>(P-1))&1))){C.push(b);D.push(m);}return;}
   const forced=(b>>>t)&1? -1 : (known>>>t)&1;
   const needed=prev?1-((b>>>(t-1))&1): -1;
   for(let z=0;z<=1;z++)if((forced<0||forced===z)&&(needed<0||needed===z))
      rec(t+1,m+z*2**t,z,t===0?z:first);
  }
  rec(0,0,0,0);if(C.length>limit)return {P,depth:d,raw,live,stopped:'limit'};
 }
 raw.push(total);live.push(C.length);if(!C.length){let b=B[0],a=A[0],qb=(a^((b>>>1)+(b&1)*lead))&M; const terminal={depth:d,lo:b,hi:qb&~b&M};if(total){raw.push(0);live.push(0);}return {P,raw,live,terminal,stopped:'empty'};}
 A=C;B=D;
 }
 return {P,raw,live,stopped:'depth'};
}
for (const P of [7, 14, 21]) {
  const answer=exactLive(P,160000);
  if (answer.stopped!=='empty') throw Error('enumeration incomplete');
  const expected={7:15,14:19,21:239}[P];
  if (answer.raw.length-1!==expected || answer.raw[expected]!==0) throw Error('wrong extinction');
  console.log(JSON.stringify(answer));
}
