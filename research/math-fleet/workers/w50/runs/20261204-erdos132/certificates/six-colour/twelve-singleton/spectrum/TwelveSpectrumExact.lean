import TwelveSpectrum00
import TwelveSpectrum01
import TwelveSpectrum02
import TwelveSpectrum03
import TwelveSpectrum04
import TwelveSpectrum05
import TwelveSpectrum06
import TwelveSpectrum07
import TwelveSpectrum08
import TwelveSpectrum09
import TwelveSpectrum10
import TwelveSpectrum11
import TwelveSpectrum12
import TwelveSpectrum13
import TwelveSpectrum14
import TwelveSpectrum15
import TwelveSpectrum16
import TwelveSpectrum17
import TwelveSpectrum18
import TwelveSpectrum19
import TwelveSpectrum20
import TwelveSpectrum21
import TwelveSpectrum22
import TwelveSpectrum23
import TwelveSpectrum24
import TwelveSpectrum25
import TwelveSpectrum26
import TwelveSpectrum27
import TwelveSpectrum28
import TwelveSpectrum29
import TwelveSingletonComplete

namespace Erdos132.TwelveSingleton
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem familyChecked : index.family=true := by
  change ((((bucketPage00.family && (bucketPage01.family && bucketPage02.family)) && ((bucketPage03.family && bucketPage04.family) && (bucketPage05.family && bucketPage06.family))) && (((bucketPage07.family && bucketPage08.family) && (bucketPage09.family && bucketPage10.family)) && ((bucketPage11.family && bucketPage12.family) && (bucketPage13.family && bucketPage14.family)))) && (((bucketPage15.family && (bucketPage16.family && bucketPage17.family)) && ((bucketPage18.family && bucketPage19.family) && (bucketPage20.family && bucketPage21.family))) && (((bucketPage22.family && bucketPage23.family) && (bucketPage24.family && bucketPage25.family)) && ((bucketPage26.family && bucketPage27.family) && (bucketPage28.family && bucketPage29.family)))))=true
  rw [family00,family01,family02,family03,family04,family05,family06,family07,family08,family09,family10,family11,family12,family13,family14,family15,family16,family17,family18,family19,family20,family21,family22,family23,family24,family25,family26,family27,family28,family29]

theorem exact_spectrum_totals : index.spectrumTotals=⟨186,131,108,19⟩ := by
  change (SpectrumTotals.plus (SpectrumTotals.plus (SpectrumTotals.plus (SpectrumTotals.plus bucketPage00.spectrumTotals (SpectrumTotals.plus bucketPage01.spectrumTotals bucketPage02.spectrumTotals)) (SpectrumTotals.plus (SpectrumTotals.plus bucketPage03.spectrumTotals bucketPage04.spectrumTotals) (SpectrumTotals.plus bucketPage05.spectrumTotals bucketPage06.spectrumTotals))) (SpectrumTotals.plus (SpectrumTotals.plus (SpectrumTotals.plus bucketPage07.spectrumTotals bucketPage08.spectrumTotals) (SpectrumTotals.plus bucketPage09.spectrumTotals bucketPage10.spectrumTotals)) (SpectrumTotals.plus (SpectrumTotals.plus bucketPage11.spectrumTotals bucketPage12.spectrumTotals) (SpectrumTotals.plus bucketPage13.spectrumTotals bucketPage14.spectrumTotals)))) (SpectrumTotals.plus (SpectrumTotals.plus (SpectrumTotals.plus bucketPage15.spectrumTotals (SpectrumTotals.plus bucketPage16.spectrumTotals bucketPage17.spectrumTotals)) (SpectrumTotals.plus (SpectrumTotals.plus bucketPage18.spectrumTotals bucketPage19.spectrumTotals) (SpectrumTotals.plus bucketPage20.spectrumTotals bucketPage21.spectrumTotals))) (SpectrumTotals.plus (SpectrumTotals.plus (SpectrumTotals.plus bucketPage22.spectrumTotals bucketPage23.spectrumTotals) (SpectrumTotals.plus bucketPage24.spectrumTotals bucketPage25.spectrumTotals)) (SpectrumTotals.plus (SpectrumTotals.plus bucketPage26.spectrumTotals bucketPage27.spectrumTotals) (SpectrumTotals.plus bucketPage28.spectrumTotals bucketPage29.spectrumTotals)))))=_
  rw [totals00,totals01,totals02,totals03,totals04,totals05,totals06,totals07,totals08,totals09,totals10,totals11,totals12,totals13,totals14,totals15,totals16,totals17,totals18,totals19,totals20,totals21,totals22,totals23,totals24,totals25,totals26,totals27,totals28,totals29]

theorem every_compatible_spectrum {c d : Card} (hc : c∈inputs) (hd : d∈inputs)
    {i j : Nat} (hi : i<7) (hj : j<7) (same : face c i=face d j) (different : profile c i≠profile d j) :
    ∃ row ∈ reportedSpectra, (spectrum (face c i) (profile c i) (profile d j)).Perm row :=
  compatible_spectrum forwardChecked familyChecked hc hd hi hj same different

end Erdos132.TwelveSingleton
#print axioms Erdos132.TwelveSingleton.familyChecked
#print axioms Erdos132.TwelveSingleton.exact_spectrum_totals
#print axioms Erdos132.TwelveSingleton.every_compatible_spectrum
