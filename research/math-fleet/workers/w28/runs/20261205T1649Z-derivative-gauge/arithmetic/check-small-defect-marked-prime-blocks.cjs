"use strict";
function run() {
 function gcd(a,b) { if (a<0n)a=-a;if(b<0n)b=-b;while(b)[a,b]=[b,a%b];return a; }
 class Q {
  constructor(n,d=1n) { n=BigInt(n);d=BigInt(d);if(d<0n){d=-d;n=-n;}if(!d)throw Error("zero denominator"); const g=gcd(n,d);this.n=n/g;this.d=d/g; }
  add(b){b=q(b);return new Q(this.n*b.d+b.n*this.d,this.d*b.d);}
  sub(b){b=q(b);return new Q(this.n*b.d-b.n*this.d,this.d*b.d);}
  mul(b){b=q(b);return new Q(this.n*b.n,this.d*b.d);}
  div(b){b=q(b);return new Q(this.n*b.d,this.d*b.n);}
  pow(k){return new Q(this.n**BigInt(k),this.d**BigInt(k));}
  le(b){b=q(b);return this.n*b.d<=b.n*this.d;}
  eq(b){b=q(b);return this.n===b.n&&this.d===b.d;}
  abs(){return new Q(this.n<0n?-this.n:this.n,this.d);}
 }
 function q(n){return n instanceof Q?n:new Q(n);}
 function ensure(ok,why){if(!ok)throw Error(why);}
 function prime(n){if(n<2n)return false;for(let i=2n;i*i<=n;i++)if(n%i===0n)return false;return true;}
 const out={genuine_constructed_blocks:0,rank3:0,rank4:0,rank5:0,inverse_block_identities:0,terminal_pair_defects_below_one:0,taylor_window_bounds:0,nonadjacent_blocks:0,sparse_gap_identities:0,eisenstein_bins:0,largest_eisenstein_multiplicity:0};
 const rays=[[q(1),q(1),q(1)],[new Q(1,2),new Q(2,3),q(1)],[new Q(1,2),new Q(2,3),new Q(3,4),q(1)],[new Q(1,2),new Q(3,5),new Q(2,3),new Q(4,5),q(1)]];
 for(const rho of rays)for(const target of [101n,251n,503n,1009n,2003n,4001n]){
   const ps=[];for(const a of rho){let v=(a.n*target+a.d-1n)/a.d;if(ps.length&&v<=ps.at(-1))v=ps.at(-1)+1n;while(!prime(v))v++;ps.push(v);}
   const k=ps.length,P=ps.at(-1),d=ps.reduce((a,b)=>a*b,1n),f=ps.reduce((a,b)=>a*(b-1n),1n),B=5n*9973n,F=4n*9972n,m=B*d;
   const beta=rho.map(a=>q(1).div(a)),S1=beta.reduce((a,b)=>a.add(b),q(0));let S2=q(0),S3=q(0);
   for(let i=0;i<k;i++)for(let j=i+1;j<k;j++){S2=S2.add(beta[i].mul(beta[j]));for(let l=j+1;l<k;l++)S3=S3.add(beta[i].mul(beta[j]).mul(beta[l]));}
   const z=ps.reduce((a,r,i)=>a.add(beta[i].pow(2).mul(r)),q(0)).div(S1);
   const w=ps.map((r,i)=>q(r).sub(rho[i].mul(z)));let L=q(1),form=q(0);
   ensure(w.reduce((a,b,i)=>a.add(b.mul(beta[i].pow(2))),q(0)).eq(0),"intercept");
   for(let i=0;i<k;i++){if(L.le(w[i].abs()))L=w[i].abs();form=form.add(w[i].pow(2).mul(beta[i].pow(3)));
     for(let j=0;j<k;j++)if(j!==i)form=form.add(w[i].mul(beta[i].pow(2)).mul(beta[j]));}
   const invY=new Q(d-f,d),y=q(1).div(invY);
   const scaled=invY.mul(z.pow(3)).sub(S1.mul(z.pow(2))).add(S2.mul(z));
   ensure(scaled.sub(form.add(S3)).abs().mul(z).le(L.add(1).pow(3).mul(1000000n)),"Taylor remainder");
   for(const T of [P**3n,4n*P**3n,P**3n*BigInt(Math.floor(Math.sqrt(Number(P)))),P**4n]){
     const x=new Q(F*f*T-m,m*T),Qb=q(F).div(q(F).sub(q(B).mul(x))),Qm=q(1).add(x.mul(T));
     const C=q(d).sub(Qb.mul(d-f));
     ensure(C.eq(q(m).div(T).div(q(F).sub(q(B).mul(x)))),"true block defect");
     ensure(Qb.eq(y.mul(Qm).div(Qm.add(y).sub(1))),"inverse block slope");
     ensure(C.eq(q(d).mul(y.sub(1)).div(Qm.add(y).sub(1))),"terminal block defect");
     ensure(q(1).div(Qb).sub(invY).eq(C.div(Qb.mul(d))),"quadratic shell");
     out.genuine_constructed_blocks++;out["rank"+k]++;out.inverse_block_identities++;out.taylor_window_bounds++;
     if(P<9973n)out.nonadjacent_blocks++;
     for(let i=0;i<k;i++)for(let j=i+1;j<k;j++){const di=ps[i]*ps[j],fi=(ps[i]-1n)*(ps[j]-1n),yi=new Q(di,di-fi);
       if(q(di).mul(yi.sub(1)).div(Qm.add(yi).sub(1)).le(1))out.terminal_pair_defects_below_one++;}
     if(k!==3)continue;
     for(let i=0;i<3;i++)for(let j=i+1;j<3;j++){
       const r=ps[i],b=ps[j]-r,s=ps[3-i-j],pair=r*(r+b),tt=2n*r+b-1n,den=q(pair).sub(Qb.mul(tt));
       const crit=Qb.mul((r-1n)*(r+b-1n)).div(den);
       ensure(crit.sub(Qb).mul(den).eq(Qb.mul(Qb.sub(1)).mul(tt)),"two-pole numerator");
       ensure(Qb.mul(Qb.sub(1)).mul(4).add(b*b).sub(Qb.mul(2).sub(1).pow(2)).eq(b*b-1n),"positive residues");
       ensure(q(s).sub(crit).eq(q(s*(s-1n)).div(Qm.add(s).sub(1))),"ordered third offset");
       out.sparse_gap_identities++;
     }
   }
 }
 const bins=new Map();
 for(let a=-30;a<=30;a++)for(let b=-30;b<=30;b++){const n=a*a+a*b+b*b;
   ensure((2*a+b)**2+3*b*b===4*n,"binary norm");if(n)bins.set(n,(bins.get(n)||0)+1);}
 for(const [n,r] of bins){let tau=0;for(let d=1;d*d<=n;d++)if(n%d===0)tau+=d*d===n?1:2;
   ensure(r<=6*tau*tau,"binary representation bound");out.eisenstein_bins++;
   out.largest_eisenstein_multiplicity=Math.max(out.largest_eisenstein_multiplicity,r);}
 ensure(out.terminal_pair_defects_below_one>0&&out.nonadjacent_blocks>0,"genuine small defects");
 return out;
}
module.exports={run};
if(require.main===module)console.log(JSON.stringify(run(),null,2));
