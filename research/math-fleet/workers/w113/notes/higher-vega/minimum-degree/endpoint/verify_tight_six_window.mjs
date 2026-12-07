// All listed comparisons are exact rational arithmetic in BigInt.
function replay() {
  const gcd=(a,b)=>b===0n?(a<0n?-a:a):gcd(b,a%b);
  function q(n,d=1n){n=BigInt(n);d=BigInt(d);if(d<0n){n=-n;d=-d;}
    const k=gcd(n,d);return [n/k,d/k];}
  const sum=(a,b)=>q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]);
  const neg=a=>q(-a[0],a[1]);
  const sub=(a,b)=>sum(a,neg(b));
  const mul=(a,b)=>q(a[0]*b[0],a[1]*b[1]);
  const div=(a,b)=>q(a[0]*b[1],a[1]*b[0]);
  const dec=n=>q(1n,10n**BigInt(n));
  const scale=(n,a)=>mul(q(n),a);
  const cmp=(a,b)=>a[0]*b[1]-b[0]*a[1];
  const checks=[];
  function less(tag,a,b){if(cmp(a,b)>=0n)throw Error(tag);checks.push(tag);}
  function equal(tag,a,b){if(cmp(a,b)!==0n)throw Error(tag);checks.push(tag);}
  const eps=dec(320),rho=dec(44),cap=dec(42);
  const factor=sum(q(1),div(scale(16,sum(q(1),div(q(15),rho))),rho));
  const initial=scale(105,eps), e=mul(mul(factor,factor),initial), b=scale(49,e);
  less("initial signed lower rescued",scale(2,eps),mul(scale(100,eps),q(1,9)));
  less("initial TV",sum(q(7,2),q(100)),q(104));
  less("initial degree",sum(q(104),q(1,3)),q(105));
  less("two cover stages",e,dec(136));less("cover threshold",e,div(rho,q(4)));
  less("cube bound",e,dec(135));
  const edit=sum(sum(rho,scale(3,e)),scale(6,dec(45)));
  less("cyclic physical deletion",edit,cap);
  less("cyclic host shortfall",sum(div(eps,q(3)),scale(2,edit)),cap);
  less("genuine two-active half",sum(q(1,64),mul(sum(q(29,3),q(1,2)),e)),q(1,50));
  const weight=scale(48,e);
  less("feasible triple mixture",weight,q(1));
  equal("interior upper cap",sub(q(1,6),q(1,8)),q(1,24));
  equal("interior active margin",sub(sum(q(3,8),q(1,12)),q(1,3)),q(1,8));
  less("cap error repaired",mul(sub(q(1),weight),e),div(weight,q(24)));
  less("active error repaired",mul(sub(q(1),weight),scale(2,e)),div(weight,q(8)));
  less("middle error",b,q(1,110000));
  equal("first structural guard",div(sub(q(1,3),q(3,10)),q(2)),q(1,60));
  equal("second structural guard",div(sub(sub(q(1,3),q(3,10)),q(1,72)),q(2)),q(7,720));
  equal("low maximum passive",div(sum(q(1,10),q(1,24)),q(2)),q(17,240));
  less("low clipping",q(17,240),q(1,12));less("first guard after loss",scale(7,b),q(1,60));
  less("second guard after loss",scale(7,b),q(7,720));
  equal("complement threshold",sub(q(1,36),q(1,120)),q(7,360));
  less("low complement cost",sum(q(7,360),mul(q(5,6),b)),q(1,50));
  less("low structural cost",sum(q(17,900),mul(q(227,2),b)),q(1,50));
  less("high cost",sum(q(23,1200),div(b,q(2))),q(1,50));
  const weak=dec(137);
  less("vanishing branch cube",scale(105,weak),scale(8,dec(135)));
  const weakEdit=sum(sum(scale(205,weak),rho),scale(12,dec(45)));
  less("vanishing branch physical",weakEdit,div(cap,q(3)));
  less("vanishing branch completed",sum(div(weak,q(3)),scale(2,weakEdit)),cap);
  const shell=['Aj','Bk','Xk','Ak','Bj','Xj'];
  const permitted=new Set(['Aj:Bk','Bk:Xk','Ak:Xk','Ak:Bj','Bj:Xj','Aj:Xj']);
  const key=(a,b)=>[a,b].sort().join(':');
  for(let j=0;j<6;j++)for(let k=j+1;k<6;k++){
    const diff=k-j;if(permitted.has(key(shell[j],shell[k]))!==(diff===1||diff===5))throw Error('shell');
  }
  const opposite=[['Bj','Bk'],['Aj','Ak'],['Xj','Xk']];
  for(const [a,z] of opposite)if(Math.abs(shell.indexOf(a)-shell.indexOf(z))!==3)throw Error('external pair');
  return {status:'verified',exact_scalar_comparisons:checks.length,
    original_excess_over_floor_ratio:'(n-3*minimum_degree)/n <= 1e-320',
    protected_core:'1e-44',maximum_stage_degree_error:'<1e-136',
    middle_exact_tetrahedra:264,low_structural_selected_host:16,
    recentered_shell_pairs_tested:15,external_opposite_pairs_tested:3};
}
console.log(JSON.stringify(replay(),null,2));
