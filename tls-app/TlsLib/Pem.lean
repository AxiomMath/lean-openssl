import Base64

def readPemCertificates (path : String) : IO (List (List UInt8)) := do
  let text ← try IO.FS.readFile path catch _ => pure ""
  return ((text.splitOn "-----BEGIN CERTIFICATE-----").drop 1).filterMap fun block =>
    (Base64.decode ((block.splitOn "-----END").headD "")).map (·.toList)
