// Scalar bounds used at p0=.579, q=.75 and s=4e-13.
const check=(x,msg)=>{if(!x)throw Error(msg);};
const den=10n**13n,s=4n;
check(50n*158n*1000n*(3n*den+10n*s)**2n < 4n*579n**2n*(10n*den)**2n,'small sampling fraction');
check(5n*s<=den,'degree inversion');
check(100n*(2n*den+25n*s)**2n<17n*25n*den*den,'rescaled rectangle mass');
check(5n*24n*23n>51n*51n,'K exceeds one fifth');
check(51n*80n<49n*84n,'internal edge mass');
const spareNumer=100n*den-1000000n*17n*84n*s;
const spareDen=1000000n*100n*den;
check(spareNumer>0n && 4n*17n*80n*s*spareDen**2n<25n*100n*den*spareNumer**2n,'final one-sided deletion');
console.log('All exact heavy-class and large-subset constants passed.');
