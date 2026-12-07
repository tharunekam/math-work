// Exact rational checks for the widened inverse window of the cyclic-host proof.
function verify(){
 const abs=n=>n<0n?-n:n;
 const gcd=(x,y)=>{x=abs(x);y=abs(y);while(y){const r=x%y;x=y;y=r;}return x||1n;};
 const Q=(x,y=1)=>{x=BigInt(x);y=BigInt(y);if(y<0n){x=-x;y=-y;}const g=gcd(x,y);return [x/g,y/g];};
 const add=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]);
 const sub=(a,b)=>Q(a[0]*b[1]-b[0]*a[1],a[1]*b[1]);
 const mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]), sq=a=>mul(a,a),s=(n,a)=>mul(Q(n),a);
 const lt=(a,b)=>a[0]*b[1]<b[0]*a[1],le=(a,b)=>!lt(b,a);
 const repr=a=>a[0]+'/'+a[1],tiny=p=>Q(1n,10n**BigInt(p));const checks=[];
 function less(label,a,b){if(!lt(a,b))throw Error(label+': '+repr(a)+' vs '+repr(b));checks.push(label);}
 function atMost(label,a,b){if(!le(a,b))throw Error(label);checks.push(label);}
 const e=s(2,tiny(9)),th=s(4,tiny(9)),xi=tiny(42),gamma=tiny(18),tau=tiny(24);
 const thp=add(th,s(2,tau)), beta=Q(1,50);
 less('initial transfer',add(e,add(xi,add(gamma,s(5,tau)))),th);
 less('density floor',Q(3,10),sub(Q(1,3),add(xi,add(s(2,gamma),s(10,tau)))));
 less('heavy full-column upper',Q(399,20000),sub(beta,add(th,s(10,tau))));
 less('middle repaired-column gap',s(8,thp),Q(1,70000));
 less('high phase-independent selector',mul(Q(1,12),add(Q(7,30),s(7,thp))),sub(beta,thp));
 less('other high selector',mul(Q(1,24),sq(Q(7,12))),sub(beta,thp));
 const u=s(12000,add(s(8,th),s(3,tau)));
 less('small ambiguous phase pair',u,Q(1,1000));
 less('correction vanishes at density .39',add(Q(1,1000),add(Q(1,3),s(2,tau))),Q(39,100));
 less('density lower from seam',mul(Q(1,8),sq(Q(39,100))),sub(beta,th));
 less('density tangent extraction',mul(Q(1,8),sq(sub(Q(2,5),s(20,th)))),sub(beta,th));
 less('total full-column mass bound',s(27,th),mul(s(410,th),sub(Q(1,15),tau)));
 const om=add(xi,add(gamma,sq(s(410,th)))), em=add(e,om);
 less('Andrasfai-mappable deletion',om,s(3,tiny(12)));
 const ed=sub(Q(2,5),s(11,em)), al=add(Q(2,5),s(7,em)),st=s(306,em);
 less('Andrasfai density inversion',mul(Q(1,8),sq(ed)),sub(beta,em));
 less('strip deficiency denominator',Q(1,17),sub(ed,Q(17,50)));
 less('stripped mass small',st,Q(1,250));less('remaining minimum degree',mul(Q(1,3),sub(Q(1),st)),sub(Q(17,50),st));
 less('remaining independence threshold',al,mul(Q(17,42),sub(Q(1),st)));
 less('remaining density threshold',Q(347,882),ed);
 less('density monotone after stripping',Q(17,25),mul(ed,sub(Q(2),st)));
 const deletion=add(om,st);less('return-to-C5 deletion',deletion,Q(614,1000000000));less('restoration radius',deletion,tiny(6));
 const q=s(5,tiny(9)),d=s(4,tiny(10));less('short left local profile',add(mul(Q(1,5),q),d),e);
 less('short right local profile',add(add(mul(Q(3,10),q),mul(Q(1,2),sq(q))),d),e);
 less('bounded-host input slack',add(e,tiny(132)),tiny(6));less('local theorem radius',q,Q(1,12500));less('local stability tolerance',d,Q(1,4000000));
 return {status:'verified',near_half_slack:repr(e),symmetry_transfer_budget:repr(th),full_column_pair_upper:repr(u),
 andrasfai_deletion_upper:repr(om),final_C5_deletion_upper:repr(deletion),final_C5_deletion_decimal_upper:'0.000000614',
 uniform_q_radius:repr(q),uniform_q_stability_slack:repr(d),rational_checks:checks};
}
console.log(JSON.stringify(verify(),null,2));
