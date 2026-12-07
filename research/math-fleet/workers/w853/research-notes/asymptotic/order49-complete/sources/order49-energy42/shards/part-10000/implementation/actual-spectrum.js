'use strict';
function build(n,approx) {
 const G=1000000n,F=1000001n,U=1000000000n,N=BigInt(n);
 const lower=[],upper=[],ceil=(x,y)=>(x+y-1n)/y;
 for(let i=0;i<n;i++){const a=[],b=[];for(let d=0;d<n;d++){let p=0n;if(d){if(i>=d)p+=approx[i]*approx[i-d];if(i+d<n)p+=approx[i]*approx[i+d];}
  a.push(Number(p*G**2n/(U*N**2n*F**2n)));b.push(Number(ceil(p*F**2n,U*N**2n*G**2n)));}
  if(!a.concat(b).every(Number.isSafeInteger))throw Error('scale interval overflow');lower.push(a);upper.push(b);
 }
 return {lower,upper};
}
function value(n,word,mat){
 let neg=0,pos=0,square=0n;
 for(let i=0;i<n;i++){let lo=0,hi=0;for(let k=0;k<word.length;k+=2){const d=word[k],delta=word[k+1]-d,a=mat.lower[i][d],b=mat.upper[i][d];lo+=delta*(delta>=0?a:b);hi+=delta*(delta>=0?b:a);}if(!Number.isSafeInteger(lo)||!Number.isSafeInteger(hi)||lo>hi)throw Error('row perturbation interval');neg=Math.min(neg,lo);pos=Math.max(pos,hi);square+=BigInt(Math.max(Math.abs(lo),Math.abs(hi)))**2n;}
 const cap=Number((square+999999n)/1000000n);if(!Number.isSafeInteger(cap))throw Error('upper squared norm');return [neg,pos,cap];
}
function adaptSource(s) {
 const edits=[
  ['jointGain=q(0)){','jointGain=q(0),physical=null){'],
  ['pr&&pr.b2);','physical?(pr?min(pr.b2,q(physical[2],1000000000000)):q(physical[2],1000000000000)):(pr&&pr.b2));'],
  ['b2=pr?min(legacyB2,pr.b2):legacyB2,','priorB2=pr?min(legacyB2,pr.b2):legacyB2,b2=physical?min(priorB2,q(physical[2],1000000000000)):priorB2,']
 ];const lo=s.match(/const minRow=([^;\n]+);/g),hi=s.match(/const maxRow=([^;\n]+);/g);if(lo?.length!==1||hi?.length!==1)throw Error('raw row calibration');s=s.replace(lo[0],lo[0].replace('const minRow=','const gridMin=').slice(0,-1)+',minRow=physical?max(gridMin,add(1,q(physical[0],1000000000))):gridMin;');s=s.replace(hi[0],hi[0].replace('const maxRow=','const gridMax=').slice(0,-1)+',maxRow=physical?max(sub(2,minRow),min(gridMax,add(1,q(physical[1],1000000000)))):gridMax;');for(const [a,b] of edits){if(s.split(a).length!==2)throw Error('physical specialization missing '+a);s=s.replace(a,b);}return endpointSpectra(endpointCaps(extraExtend(s)));
}
function bind(core){const e=core.eng;return {...core,eng:{...e,assemble(n,A,d){const k=e.assemble(n,A,d),id='medium-primitive-54.js',patch=s=>({...s,[id]:adaptSource(s[id])});return {...k,std:patch(k.std),advanced:patch(k.advanced)};}}};}
module.exports={build,value,adaptSource,bind};
function extraExtend(src){
 const edits=[
  ['const B=down(div(max(raw,rawFloor),maxRow))','const B=down(div(max(raw,physical?max(rawFloor,q(physical[3],1000000000)):rawFloor),maxRow))'],
  ['const D=up(max(1,sub(add(mul(q(1724,1000),power(vmax,2)),mul(power(M,2),dr)),1)));','const Dgrid=up(max(1,sub(add(mul(q(1724,1000),power(vmax,2)),mul(power(M,2),dr)),1))),D=physical?min(Dgrid,up(max(1,sub(mul(power(vmax,2),q(physical[5],1000000000)),1)))):Dgrid;'],
  ['const rowSquare=up(chosen.reduce((v,c)=>min(v,q(c.u[0],1000)),min(oldRowSquare,rawRow)));','const rowGrid=up(chosen.reduce((v,c)=>min(v,q(c.u[0],1000)),min(oldRowSquare,rawRow))),rowSquare=physical?min(rowGrid,up(max(0,sub(mul(power(vmax,4),q(physical[6],1000000000)),1)))):rowGrid;'],
  ['const finiteF=chosen.reduce((v,c)=>min(v,sqrtup(q(c.g[0],1000))),min(lam,Fsigned));','const Fgrid=chosen.reduce((v,c)=>min(v,sqrtup(q(c.g[0],1000))),min(lam,Fsigned)),finiteF=physical?min(Fgrid,up(add(mul(power(vmax,2),sqrtup(add(q(31159,100000),max(0,sub(power(rawF,2),mul(2,q(physical[7],1000000000))))))),varV))):Fgrid;'],
  ['signedOp=mul(min(rawF,mul(sqrtup(q(25550,1000)),rho)),power(vmax,2));','gridSigned=mul(min(rawF,mul(sqrtup(q(25550,1000)),rho)),power(vmax,2)),signedOp=physical?min(gridSigned,mul(q(physical[4],1000000000),power(vmax,2))):gridSigned;'],
  ['const evenCap=up(add(varV,block(topEven,mixEven)));','const evenOld=up(add(varV,block(topEven,mixEven))),evenCap=physical?min(evenOld,up(add(max(topEven,varV),signedOp))):evenOld;'],
  ['const eta0=min(oldEta,up(max(block(topOdd,mixOdd),evenCap)));','const etaGrid=min(oldEta,up(max(block(topOdd,mixOdd),evenCap))),eta0=physical?min(etaGrid,up(add(max(x,varV),signedOp))):etaGrid;']
 ];for(const [a,b] of edits){if(src.split(a).length!==2)throw Error('unexpected raw specialization '+a);src=src.replace(a,b);}return src;
}

function endpointCaps(s){
 function supplement(name,field,op,conv){const marks=[...s.matchAll(new RegExp('(?<![A-Za-z])'+name+'=','g'))];if(marks.length!==1)throw Error('ambiguous cap '+name+' '+marks.length);const at=marks[0].index,end=s.indexOf(';',at);const prior=s.slice(at,end).replace(name+'=','endpointPrior'+name+'=');const cap=conv('q(physical['+field+'],1000000000000)');s=s.slice(0,at)+prior+','+name+'=physical&&physical.length>=14?'+op+'(endpointPrior'+name+','+cap+'):endpointPrior'+name+s.slice(end);}
 supplement('finiteF',10,'min',x=>'sqrtup('+x+')');supplement('trueSecond',9,'max',x=>x);
 supplement('rowSquare',11,'min',x=>x);supplement('D',12,'min',x=>'max(1,sub('+x+',1))');
 const z='check(le(0,normalized),"positive stochastic permanent");';
 if(s.split(z).length!==2)throw Error('endpoint return site');s=s.replace(z,z+'if(physical&&physical.length>=14){const cap=q(physical[8],1000000000000);return {endpoint:down(mul(normalized,cap,sub(1,div(low,256)))),normalized};}');return s;
}

function endpointSpectra(s) {
 const old='const eig=spectralTrial(N,high,vmin,vmax,deltaSq,splus,sminus,signedOp,evenCap);',q='const oldEig=spectralTrial(N,high,vmin,vmax,deltaSq,splus,sminus,signedOp,evenCap),eig=physical&&physical.length>=19?{...oldEig,low:max(oldEig.low,q(physical[14],1000000000000)),high:oldEig.high?min(oldEig.high,q(physical[15],1000000000000)):q(physical[15],1000000000000),rest:min(oldEig.rest,q(physical[16],1000000000000))}:oldEig;';
 if(s.split(old).length!==2)throw Error('missing actual trial');s=s.replace(old,q);
 const ep=':evenOld;';if(s.split(ep).length!==2)throw Error('missing even block');s=s.replace('evenCap=physical?min(evenOld','evenBase=physical?min(evenOld').replace(ep,':evenOld,evenCap=physical&&physical.length>=19?min(evenBase,q(physical[16],1000000000000)):evenBase;');
 const ps='function powerSupport(t){',tail='const dd=[q(1)]';if(s.split(ps).length!==2||s.split(tail).length!==2)return s;s=s.replace(ps,'function otherPowerSupport(t){').replace(tail,'function powerSupport(t){const prior=otherPowerSupport(t);return physical&&physical.length>=19?max(prior,add(power(q(physical[14],1000000000000),2*t),power(q(physical[18],1000000000000),2*t))):prior;} '+tail);
 return s;
}