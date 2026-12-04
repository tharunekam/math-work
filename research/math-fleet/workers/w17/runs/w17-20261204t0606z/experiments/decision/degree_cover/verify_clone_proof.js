#!/usr/bin/env node
"use strict";
function literalAdj(i,j) {
 if(i<8&&j<8){const d=(j+8-i)%8;return 3<=d&&d<=5;}
 if(j<8)return literalAdj(j,i);
 if(i<8){const q=j-8;return([0,3].includes(q)&&i<3)||([1,4].includes(q)&&3<=i&&i<6)||([2,5].includes(q)&&6<=i);}
 const a=i-8,b=j-8;return(a<6&&b<6&&((a+1)%6===b||(b+1)%6===a))||(a===6&&[0,2,4,7].includes(b))||(b===6&&[0,2,4,7].includes(a))||(a===7&&[1,3,5,6].includes(b))||(b===7&&[1,3,5,6].includes(a));
}

function verifyCloneCover(witness,proof){
 const ck=(c,s)=>{if(!c) throw Error(s)};
 const exactInt=a=>Number.isSafeInteger(a),V=Array.from({length:16},(_,i)=>i);
 const bits=m=>V.filter(i=>(m>>i)&1),row=m=>V.map(i=>(m>>i)&1);
 const N=V.map(i=>V.reduce((m,j)=>m+(literalAdj(i,j)?1<<j:0),0));
 const independent=m=>bits(m).every(i=>!(N[i]&m));
 const maximal=[];for(let m=1;m<=65535;m++)if(independent(m)&&V.every(i=>m>>i&1||m&N[i]))maximal.push(m);
 ck(maximal.length===30&&JSON.stringify(maximal)===JSON.stringify(witness.maximalIndependentMasks)&&JSON.stringify(N)===JSON.stringify(witness.neighborMasks),"literal graph mismatch");
 ck(witness.degree==="341/1000"&&witness.halfGrid===1000,"unexpected domain");
 const atoms=proof.atoms,idx=new Map,atom=v=>{
   let g=0;for(let a of v){a=Math.abs(a);while(a){const b=g%a;g=a;a=b}}
   ck(g>0,"zero atom");v=v.map(x=>x/g);return v.join(",");
 };
 for(let i=0;i<atoms.length;i++){
   const v=atoms[i];ck(v.length===17&&v.every(exactInt),"invalid affine row");
   const k=atom(v);ck(!idx.has(k),"duplicate atom");idx.set(k,i+1);
 }
 const at=(v,c)=>{const k=idx.get(atom([...v,c]));ck(k,"missing input atom");return k;};
 const db=[],put=c=>{ck(new Set(c).size===c.length,"repeated literal");db.push(c)};
 const negate=r=>r.map(a=>-a);
 for(const i of V)put([at(row(1<<i),0)]);
 for(const m of N)put([at(negate(row(m)),341)]);
 for(const m of maximal)put([at(negate(row(m)),400)]);
 put([at(negate(row(255)),500)]);put([at(V.map(i=>((27136>>i)&1)-((38144>>i)&1)),0)]);
 put([at(negate(row(65535)),1000)]);put([at(row(65535),-1000)]);
 let profiles=0,maxQ=0;
 for(const w of witness.witnesses){
   const s=w.half;ck(s.length===16&&s.every(x=>exactInt(x)&&x>=0)&&s.reduce((a,b)=>a+b)===500,"invalid seed half");
   const q=V.reduce((r,i)=>r+bits(N[i]).reduce((a,j)=>a+s[i]*s[j],0),0);
   ck(q===w.orderedEnergyNumerator&&q<=40000,"bad seed energy");
   for(const groups of w.groupCovers){
     let used=0,mass=0,ordered=0;
     for(const [C,h] of groups){
       ck(exactInt(C)&&C>0&&C<=65535&&!(C&used)&&exactInt(h)&&h>0,"bad class");
       ck(bits(C).reduce((a,i)=>a+s[i],0)===h,"class mass mismatch");
       used|=C;mass+=h;
       for(const [D,k] of groups)if(bits(C).some(i=>N[i]&D))ordered+=h*k;
     }
     ck(mass===500&&ordered<=40000,"quotient ordered energy exceeds bound");
     maxQ=Math.max(maxQ,ordered);
     put(groups.map(([C,h])=>-at(row(C),-h)));profiles++;
   }
 }
 const inputRows=db.length;
 const lit=i=>ck(exactInt(i)&&i!==0&&Math.abs(i)<=atoms.length,"invalid literal");
 const big=atoms.map(r=>r.map(BigInt));let exactSteps=0;
 for(const [c,nn]of proof.theory){
   ck(c.length===nn.length&&c.length>0,"bad Farkas arity");
   const comb=Array(17).fill(0n);let strict=false;
   for(let k=0;k<c.length;k++){
     const i=c[k],n=nn[k];lit(i);ck(exactInt(n)&&n>0,"bad Farkas multiplier");
     const z=BigInt(n)*(i>0?1n:-1n);
     for(let j=0;j<17;j++)comb[j]+=z*big[Math.abs(i)-1][j];
     if(i>0)strict=true;
   }
   // A positive literal means T>=0. Falsifying it gives T<0. Falsifying
   // a negative literal gives -T<=0. Their nonnegative sum cannot have a
   // positive constant, nor a zero constant if a strict row participates.
   ck(comb.slice(0,16).every(u=>u===0n)&&
      (comb[16]>0n||(comb[16]===0n&&strict)),"invalid Farkas contradiction");
   put(c);exactSteps+=c.length;
 }
 let hints=0;
 for(const [cl,path]of proof.rup){
   const assigned=new Int8Array(atoms.length+1);
   for(const x of cl){lit(x);const y=Math.abs(x),sg=x>0?-1:1;ck(!assigned[y]||assigned[y]===sg,"tautological target");assigned[y]=sg;}
   ck(path.length>0,"missing RUP path");
   for(let t=0;t<path.length;t++){
     const h=path[t];ck(exactInt(h)&&h>=0&&h<db.length,"forward/nonexistent hint");
     let u=0;
     for(const l of db[h]){
       const f=assigned[Math.abs(l)]*(l>0?1:-1);
       if(f===1)throw Error("satisfied hint");
       if(f===0){ck(u===0,"nonunit intermediate hint");u=l;}
     }
     if(t+1===path.length)ck(u===0,"final hint did not conflict");
     else{ck(u!==0,"early conflict");assigned[Math.abs(u)]=u>0?1:-1;}
   }
   put(cl);hints+=path.length;
 }
 ck(proof.rup.length>0&&db[db.length-1].length===0,"missing refutation");
 return {degree:"341/1000",literal_edges:N.reduce((n,m)=>n+bits(m).length,0)/2,
   seed_halves:witness.witnesses.length,validated_clone_profiles:profiles,maximum_quotient_energy_numerator_over_1000000:maxQ,
   arithmetic_atoms:atoms.length,initial_clauses:inputRows,integer_farkas_clauses:proof.theory.length,
   nonzero_farkas_coefficients:exactSteps,checked_RUP_clauses:proof.rup.length,checked_unit_hints:hints,derived_empty_clause:true};
}
if(typeof require!=="undefined"&&require.main===module){
 const read=p=>JSON.parse(require("fs").readFileSync(p,"utf8"));
 console.log(JSON.stringify(verifyCloneCover(read(process.argv[2]),read(process.argv[3])),null,2));
}
