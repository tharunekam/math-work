"use strict";
const fs=require('fs');
function check(ok,label){if(!ok)throw Error(label);}
function mk(name,base,change){const s=change(fs.readFileSync(base,'utf8'));fs.writeFileSync(name,s);}
const N=49,U=49;
mk('natural-calibration-58.js','cutoff-61-calibration.js',s=>s.replace('for(let n=61;n<70;n++)','for(let n=49;n<=49;n++)').replace('q(1100,1000)','q(1105,1000)').replaceAll('31122','31155').replaceAll('31134','31159').replaceAll('6535','6541').replaceAll('6529','6539').replaceAll('.06535','.06541').replaceAll('.06529','.06539').replace('[61,69]','[49,49]').replace(/trueFourthTrace:\[[^\]]+\]/,'trueFourthTrace:[".06539",".06541"]'));
mk('natural-trial-58.js','signed-odd-trial-61.js',s=>s.replaceAll('178500','178690').replaceAll('.178500','.178690').replaceAll('178000','178680').replaceAll('.178000','.178680').replaceAll('89260','89410').replaceAll('.089260','.089410').replaceAll('97n**2n','149n**2n').replaceAll('.000097','.000149').replaceAll('426n*W','430n*W').replaceAll('".426"','".430"'));
mk('raw-prefix-gram-58.js','raw-prefix-gram.js',s=>s.replace('>34*wf','>35*wf').replace('specialUpper:34','specialUpper:35'));
function verify(){
 const z=require('./inputs-58-60.json'),fresh=k=>require('./'+k).verify(N,U);
 const compare=(label,x,y)=>check(JSON.stringify(x)===JSON.stringify(y),label);
 for(const k of ['cutoff-350-fourier','signed-natural-lags','tensor-band-schur','marked-natural-band-gram','all-permutation-raw-overlap','path-entry-transport'])compare(k,z[k],fresh(k));
 compare('natural powers',z.schatten,fresh('natural-schatten-tangents'));compare('inverse residual',z.adjoint,fresh('natural-adjoint-schatten'));
 const cal=require('./natural-calibration-58').verify(),trial=fresh('natural-trial-58'),prefix=fresh('raw-prefix-gram-58'),abel=fresh('raw-abel-scale'),pair=fresh('signed-natural-lags');
 const normal=require('../../arithmetic/natural-normalized-21-169.json'),rows=require('../../arithmetic/exact-cofactor-lags-21-60.json').filter(v=>v.order>=N&&v.order<=U);
 compare('raw signed records',z.records,rows);const esp=require('./centered-esp-by-degree-21-169.json');compare('degree constants',z.esp,esp.rows.filter(v=>v.n>=N&&v.n<=U));const shapes=require('./interpolation-shape'),profile=require('./natural-profile/profile.json');
 compare('small shape',z.shape,shapes.verify(profile,N,45));compare('medium shape',z.mediumShape,shapes.verify(profile,N,150));
 compare('odd Fourier',z.odd,require('./sector-fourier-natural').verify(N,U,true));compare('even Fourier',z.even,require('./sector-fourier-natural').verify(N,U,false));
 check(BigInt(shapes.verify(profile,N,0).maximumRawEntry)<=1724000000n,'natural entry bound');
 const sc=z['tensor-band-schur'];check(sc.signedUpper<=25550000&&sc.fullUpper<=25597000,'operator tensor');
 const marked=z['marked-natural-band-gram'];check(marked.diagonal<=6966000000000&&marked.offDiagonal<=220000000000,'mixed contraction');
 check(z['all-permutation-raw-overlap'].overlap>=281830000,'all-band overlap');check(235n**2n*1000n+256500000n>=311590000n,'even spectrum');
 check(BigInt(z.schatten.powers[13][1])*1000n**14n<=501n**14n*10000000000000n,'natural top eigenvalue');
 check(BigInt(pair.lagUpper)<=3330000000n&&BigInt(pair.lagLower)>=-17800000000n,'natural signed lag');
 const second=require('./discrete-assignment-raw-second').verify(N,U,145,1000,1000);check(second.upper[0]<=500,'raw second moment');
 const norm=[];for(const a of rows){const n=a.order,v=normal.rows.find(w=>w.order===n);check(a.units==='100000000000'&&a.scaleError==='1.000001 multiplicative'&&a.naturalPermanent===v.permanent&&a.lagRows.length===n-2,'natural cofactor identity '+n);for(const lag of a.lagRows)check(BigInt(lag[0])>=BigInt(a.minimumLagSum)&&BigInt(lag[1])<=BigInt(a.maximumGradientLength)&&BigInt(lag[2])<=BigInt(a.maximumLagOperator),'individual lag bound');
 check(BigInt(v.normalizedLower)>=1191000000000n&&BigInt(v.normalizedUpper)<=1193400000000n,'original comparison constant');const r=require('./raw-squared-lag-gram').verify(n,n);check(r.lowerAdjacentSquaredProduct>0&&r.rawLowerUnits>=-3400000000&&r.diagonalGram<=154000000000&&r.offGram<=148000000000,'second trace lag');
 const degree=z.esp.find(v=>v.n===n).squaredMillionths;for(let j=0;j<=n;j++)check(degree[j]<=(j>=7&&j<=n-7?1410000:1751000),'unconditional angular bound');norm.push([n,v.normalizedLower,v.normalizedUpper,a.RoperatorUpper,a.minimumLagSum,a.maximumGradientLength,a.maximumLagOperator]);}
 return {orders:[N,U],cal,trial,prefix,abel,normalized:norm};}
module.exports={verify};if(require.main===module)console.log(JSON.stringify(verify()));
