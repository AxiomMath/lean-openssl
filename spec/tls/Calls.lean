module

/-!
# Application calls on a TLS connection and their results

Sources: none
-/

namespace Spec.TlsConn

/-- The application calls available after setup. -/
public inductive Call where
  /-- `BIO_write` appends server bytes to the input BIO. -/
  | bioWrite (bs : List UInt8)
  /-- `BIO_read` drains up to `n` bytes from the output BIO. -/
  | bioRead (n : Nat)
  /-- `SSL_connect` starts or resumes the handshake with the available input. -/
  | connect
  /-- `SSL_read_ex` reads up to `n` application bytes. -/
  | readEx (n : Nat)
  /-- `SSL_write_ex` writes application data to the server. -/
  | writeEx (data : List UInt8)
  /-- `SSL_shutdown` sends `close_notify`. A second call waits for the peer to close. -/
  | shutdown
  /-- `SSL_get_error` classifies the last return value. -/
  | getError (ret : Int)
  deriving @[expose] DecidableEq, Repr

/-- The return value and any output parameters of a call. -/
public inductive Result where
  /-- The return value only. -/
  | ret (r : Int)
  /-- The return value and the bytes the call wrote into the app's buffer. -/
  | retBytes (r : Int) (bs : List UInt8)
  /-- The return value and the number of bytes the call took. -/
  | retCount (r : Int) (n : Nat)
  deriving @[expose] DecidableEq, Repr

end Spec.TlsConn
