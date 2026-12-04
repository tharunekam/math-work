import Row6Checker

namespace Row6.CompositionPilot

def pilotParams : Params := ⟨5, 2, 8796093022208⟩

def cert_000 : Cert := .T

def cert_001 : Cert := .T

def cert_002 : Cert := .A 28 [2] cert_001

def cert_003 : Cert := .K [] 1 2 cert_000 cert_002

def cert_004 : Cert := .A 19 [3] cert_003

def cert_005 : Cert := .O 13

def cert_006 : Cert := .A 16 [3] cert_005

def cert_007 : Cert := .K [7] 0 1 cert_004 cert_006

def cert_008 : Cert := .A 13 [3] cert_007

def cert_009 : Cert := .T

def cert_010 : Cert := .A 12 [3] cert_009

def cert_011 : Cert := .K [] 0 3 cert_008 cert_010

end Row6.CompositionPilot
